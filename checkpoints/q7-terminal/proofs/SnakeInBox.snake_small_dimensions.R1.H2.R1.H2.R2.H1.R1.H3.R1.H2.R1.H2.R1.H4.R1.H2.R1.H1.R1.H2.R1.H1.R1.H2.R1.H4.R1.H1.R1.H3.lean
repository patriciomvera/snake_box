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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 1275109379))) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 10939850883))) (.fork (.fork (leaf 10939949187) (leaf 58638879653990817760051331)) (.fork (leaf 11545476112387) (leaf 11545744547843))))) (.fork (.fork (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37935634227203))) (.fork (.fork (leaf 81922811273347) (leaf 108311090339971)) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 39033669476355))) (.fork (.fork (leaf 39035280089091) (leaf 109410601984131)) (.fork (leaf 109411004637315) (leaf 109411541508227))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 109412615250051) (.fork (leaf 1122313) (leaf 84122371432581))) (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 7379454317793297612932) (leaf 41232692764675)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 41234571812867) (leaf 111609893707907))) (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (leaf 1155085))))) (.fork (.fork (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 112711552868493))) (.fork (.fork (leaf 7526974222789667537028) (leaf 7527046286980775231620)) (.fork (leaf 81605370723237347941498886) (leaf 96217938927759)))) (.fork (.fork (leaf 114910844559501) (.fork (leaf 114910844559497) (leaf 6493974569610265067656))) (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638256168252850316)) (.fork (leaf 7674638256168252850312) (leaf 14844816416771))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 85222151577731) (.fork (leaf 98416291111043) (leaf 98416693764227))) (.fork (leaf 7748434236364146507923) (.fork (leaf 1220629) (leaf 29138736029715)))) (.fork (.fork (leaf 29139004465171) (.fork (leaf 46732801122323) (leaf 29139004497941))) (.fork (.fork (leaf 29138736029701) (leaf 29139004465157)) (.fork (leaf 46732801187861) (leaf 46732801122309))))) (.fork (.fork (.fork (leaf 117108257235091) (.fork (leaf 117108257235077) (leaf 1237015))) (.fork (.fork (leaf 87421443301523) (leaf 118208171548823)) (.fork (leaf 1253401) (leaf 48930482233353)))) (.fork (.fork (leaf 84626873552489231146975240) (.fork (leaf 101715094462601) (leaf 119307280507017))) (.fork (.fork (leaf 101715094446217) (leaf 7969714099905612644488)) (.fork (leaf 7969822190145161576596) (leaf 7969822190145161576584))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7969822190145161560200) (.fork (leaf 1269787) (leaf 32437673631771))) (.fork (.fork (leaf 32437539397651) (leaf 50031738724379)) (.fork (leaf 85232590957989897410068490) (leaf 102815008776339)))) (.fork (.fork (leaf 120407194820755) (.fork (leaf 120409073901723) (leaf 120409073868947))) (.fork (.fork (leaf 6862900449933387776138) (leaf 8043618171440365453450)) (.fork (leaf 18143888236565) (leaf 51129237069845))))) (.fork (.fork (.fork (leaf 18143888187405) (.fork (leaf 51129505521685) (leaf 85835946946058649289785356))) (.fork (.fork (leaf 85837127663781805736280084) (leaf 85837127663780156267462668)) (.fork (leaf 85837127663781805736230924) (leaf 1302559)))) (.fork (.fork (leaf 86441664369572064459407374) (.fork (leaf 105014032031895) (leaf 122606218076311))) (.fork (.fork (leaf 122608365592731) (leaf 7010483411371519295630)) (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8191210140627843104910) (.fork (leaf 8191210140627843072142) (leaf 1318945))) (.fork (leaf 18144022470681) (.fork (leaf 35736342749213) (leaf 35736342749209)))) (.fork (.fork (leaf 35736342749201) (.fork (leaf 53330676293663) (leaf 35736342732825))) (.fork (.fork (leaf 53328528777241) (leaf 35736342732817)) (.fork (leaf 53330676293661) (leaf 53330676293657))))) (.fork (.fork (.fork (leaf 88521357598865) (.fork (leaf 123705863954585) (leaf 123705863954577))) (.fork (.fork (leaf 123705863905425) (leaf 23641983311875)) (.fork (leaf 23642117529603) (leaf 91820295217283)))) (.fork (.fork (leaf 98417364983939) (.fork (leaf 124805644050563) (leaf 94019452690563))) (.fork (.fork (leaf 98417499201667) (leaf 98417767637123)) (.fork (leaf 124806046703747) (leaf 8338730055520019054755))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1351717) (.fork (leaf 29139809902627) (leaf 29140078338083))) (.fork (.fork (leaf 55528894275619) (leaf 29140078370853)) (.fork (leaf 29139809902597) (leaf 55528894308389)))) (.fork (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528894275589))) (.fork (.fork (leaf 95119098552483) (leaf 125905692565667)) (.fork (leaf 125905692598437) (leaf 125905692565637))))) (.fork (.fork (.fork (leaf 6641602578041397330052) (.fork (leaf 8412526040113757855906) (leaf 8412526037914533249156))) (.fork (.fork (leaf 8412526040113556504708) (leaf 8412526040113757855876)) (.fork (leaf 88859811120685952352403462) (leaf 96218610196643)))) (.fork (.fork (leaf 127005338443943) (.fork (leaf 127005338427555) (leaf 8486322021408760414342))) (.fork (.fork (leaf 8486322024707362447494) (leaf 1384489)) (.fork (leaf 57727649128485) (leaf 89462576903014139050622984))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (.fork (leaf 8560081976655523119240) (leaf 1400875)) (.fork (leaf 32438747504683) (leaf 58827831877675)))) (.fork (.fork (leaf 32438747488291) (.fork (leaf 58827831894059) (leaf 90068884478223274941366282))) (.fork (.fork (leaf 96218878664867) (leaf 102816082665643)) (.fork (leaf 129204361732267) (leaf 102815948431523))))) (.fork (.fork (.fork (leaf 129205167038635) (.fork (leaf 102816082649251) (leaf 129204361715875))) (.fork (.fork (leaf 129205167055019) (leaf 6862972516324592599178)) (.fork (leaf 8633913990596238000266) (leaf 1417261)))) (.fork (.fork (leaf 59926403964965) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651596))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 103915460059277)) (.fork (leaf 130304812884139) (leaf 130303739125901))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 103915460010125) (.fork (leaf 130303739076749) (leaf 8707709976289488486564))) (.fork (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540)) (.fork (leaf 8707709974640019669132) (leaf 1433647)))) (.fork (.fork (leaf 61026184060971) (.fork (leaf 61026049810471) (leaf 97318524510375))) (.fork (.fork (leaf 131403519221931) (leaf 131403519221927)) (.fork (leaf 105015105904807) (leaf 131404458746023))))) (.fork (.fork (.fork (leaf 7010555477762724118670) (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726))) (.fork (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)) (.fork (leaf 1450033) (leaf 35737416622125)))) (.fork (.fork (leaf 35737416622121) (.fork (leaf 35737416622097) (leaf 62126769446959))) (.fork (.fork (leaf 35737416605737) (leaf 62125695672361)) (.fork (leaf 35737416605713) (leaf 62126769446957))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35737416572945) (.fork (leaf 62126769446953) (leaf 62126769446929))) (.fork (leaf 97318524526761) (.fork (leaf 97318524526737) (leaf 132503030849709)))) (.fork (.fork (leaf 97318524493969) (.fork (leaf 132503030849681) (leaf 132503030833297))) (.fork (.fork (leaf 132503030800529) (leaf 1466419)) (.fork (leaf 63225878454323) (leaf 63225475784739))))) (.fork (.fork (.fork (leaf 63225475784723) (.fork (leaf 133603213598883) (leaf 133603213598867))) (.fork (.fork (leaf 29140480991253) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676))) (.fork (.fork (leaf 9150449853405433594024) (leaf 1531963)) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 94905178124558541550665754) (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562))) (.fork (.fork (leaf 105016045559963) (leaf 103916399583387)) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)))) (.fork (.fork (leaf 9224227824150620029082) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890))) (.fork (.fork (leaf 9224227823600260169882) (leaf 1548349)) (.fork (leaf 35738222026805) (leaf 35738222026797))))) (.fork (.fork (.fork (leaf 35738222026781) (.fork (leaf 68723839311931) (leaf 33539064504349))) (.fork (.fork (leaf 68723570860085) (leaf 68723570860061)) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (.fork (leaf 68723839311901) (leaf 33538661785629)) (.fork (leaf 68723570810925) (leaf 68723570810909))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68723570745373) (.fork (leaf 139100906021037) (leaf 7084401006900703232156))) (.fork (.fork (leaf 9298023808193998979228) (leaf 105015911243935)) (.fork (leaf 140200551866527) (leaf 140200551768223)))) (.fork (.fork (leaf 9371810785588483047582) (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696))) (.fork (.fork (leaf 96718788228421268288176160) (leaf 96718788228420168508112928)) (.fork (leaf 1613893) (leaf 97926681079912863791333380))))) (.fork (.fork (.fork (leaf 125908377215173) (.fork (leaf 125908377247941) (leaf 125907840311429))) (.fork (.fork (leaf 125908377182341) (leaf 8412670172896167502018)) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)))) (.fork (.fork (leaf 70) (.fork (leaf 198) (leaf 4899528711))) (.fork (.fork (leaf 6912925767) (leaf 6912794631)) (.fork (leaf 807167736395659413314345648134) (leaf 15503794375))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15503777927) (.fork (leaf 69521130762156212991049862) (leaf 48933166964805))) (.fork (.fork (leaf 57730333745223) (leaf 114912455614661)) (.fork (leaf 119310502125765) (leaf 128106595147973)))) (.fork (.fork (leaf 110514274869385) (.fork (leaf 128107668906183) (leaf 8560262142083443753096))) (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 6107537483) (leaf 7181279307))))) (.fork (.fork (.fork (leaf 7181393995) (.fork (leaf 817072465783336024931681452042) (leaf 14698520779))) (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 15772377291) (leaf 14698504331)))) (.fork (.fork (leaf 15772246155) (.fork (leaf 70730204155725631133859978) (leaf 1679437))) (.fork (.fork (leaf 42336231399437) (leaf 59929625469003)) (.fork (leaf 51132458688525) (leaf 114912724082885))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 112713566560397) (.fork (leaf 121509793849485) (leaf 130305886871693))) (.fork (leaf 44535523139655) (.fork (leaf 52232104534087) (leaf 61028197556295)))) (.fork (.fork (leaf 43435743043599) (.fork (leaf 1712209) (leaf 53331750395977))) (.fork (.fork (leaf 62128917192777) (leaf 123709085556881)) (.fork (leaf 123709085524113) (leaf 132506252353681))))) (.fork (.fork (.fork (leaf 8855378520966094717072) (.fork (leaf 133605092925651) (leaf 133605361361107))) (.fork (.fork (leaf 133604958691475) (leaf 133605361344659)) (.fork (leaf 1744981) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974726246480931749908) (.fork (leaf 121510330785989) (leaf 121510599237829))) (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9003002017000365523092) (.fork (leaf 9003002018649834291348) (leaf 1761367))) (.fork (.fork (leaf 52232775721031) (leaf 48934106488855)) (.fork (leaf 122610110881991) (leaf 135804250415303)))) (.fork (.fork (leaf 135804653068487) (.fork (leaf 9076798002144061571222) (leaf 1777753))) (.fork (.fork (leaf 66526426882133) (leaf 66526963769431)) (.fork (leaf 66526426882073) (leaf 66526963769429))))) (.fork (.fork (.fork (leaf 66526426865737) (.fork (leaf 66526963769417) (leaf 66526963769369))) (.fork (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)) (.fork (leaf 123709622509781) (leaf 136903762043093)))) (.fork (.fork (leaf 119311441764505) (.fork (leaf 123709622509721) (leaf 123709622493385))) (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026697) (leaf 119311307448473))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136903762026649) (.fork (leaf 123709622395033) (leaf 136904298930329))) (.fork (.fork (leaf 9150593986187843141784) (leaf 1794139)) (.fork (leaf 52233044189259) (leaf 51133398212635)))) (.fork (.fork (leaf 121510733373595) (.fork (leaf 122610245001371) (leaf 120410684874907))) (.fork (.fork (leaf 138003407790235) (leaf 9224371956933029675162)) (.fork (leaf 1810525) (leaf 68725987057755))))) (.fork (.fork (.fork (leaf 68725718605909) (.fork (leaf 68725718605853) (leaf 53332555767837))) (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (leaf 68725718556701)))) (.fork (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726983244) (leaf 123709890978005))) (.fork (.fork (leaf 139103322218715) (leaf 139103053766869)) (.fork (leaf 123709890928845) (leaf 139103322218709))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139103322218701) (.fork (leaf 139103053717709) (leaf 1826911))) (.fork (.fork (leaf 69825498701911) (leaf 69825498701855)) (.fork (leaf 69825364451359) (leaf 69825364418591)))) (.fork (.fork (leaf 105784551419033653416149022) (.fork (leaf 123710025195679) (leaf 123710025162911))) (.fork (.fork (leaf 140202833862815) (leaf 140202699612375)) (.fork (leaf 140202699612319) (leaf 9371954918370892693662))))) (.fork (.fork (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 53332690051105))) (.fork (.fork (leaf 53332690018337) (leaf 53332555800609)) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)))) (.fork (.fork (leaf 123710025212113) (.fork (leaf 123710025179345) (leaf 141302345490649))) (.fork (.fork (leaf 141302345490641) (leaf 141302345474257)) (.fork (leaf 141302345441489) (leaf 8302034753247350751392))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1859683) (.fork (leaf 133606166798563) (leaf 133606435234019))) (.fork (leaf 133606032564387) (.fork (leaf 133606435250403) (leaf 133606166782115)))) (.fork (.fork (leaf 133606435217571) (.fork (leaf 1876069) (leaf 107598678076773038304280612))) (.fork (.fork (leaf 107598678058756990325784612) (leaf 130307497681093)) (.fork (leaf 130307497681061) (leaf 125909316706469))))) (.fork (.fork (.fork (leaf 130307497435301) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))) (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)))) (.fork (.fork (leaf 61029942616135) (.fork (leaf 61029808136231) (leaf 131407277777095))) (.fork (.fork (leaf 128108608413863) (leaf 131407143526599)) (.fork (leaf 135805726941383) (leaf 131407143297191))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 135805189808295) (.fork (leaf 9076870068535266394278) (leaf 1908841))) (.fork (.fork (leaf 66527500755045) (leaf 66528037642343)) (.fork (leaf 66527500754985) (leaf 66528037642341)))) (.fork (.fork (leaf 62129454227497) (.fork (leaf 66527500738633) (leaf 66527500738601))) (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (leaf 66527500509225))))) (.fork (.fork (.fork (leaf 132506789404901) (.fork (leaf 136904835916005) (leaf 128108608659625))) (.fork (.fork (leaf 132506789388489) (leaf 136904835899593)) (.fork (leaf 136904835899561) (leaf 9150666052579048063176)))) (.fork (.fork (leaf 9150666052579048063144) (.fork (leaf 9150666052579047833768) (leaf 9150666052578913616040))) (.fork (.fork (leaf 61030211084363) (leaf 59930564976683)) (.fork (leaf 61030076604459) (leaf 131407546245323))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130307900137643) (.fork (leaf 131407411962059) (leaf 131407411765419))) (.fork (leaf 9224444023324234498218) (.fork (leaf 1941613) (leaf 62129722712165)))) (.fork (.fork (leaf 68727060930667) (.fork (leaf 68726792478765) (leaf 68727060930661))) (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 68727060930637) (leaf 68727060930605))))) (.fork (.fork (.fork (leaf 68726792429613) (.fork (leaf 68726792233005) (leaf 110016382146554406048989228))) (.fork (.fork (leaf 132507057873125) (leaf 132507057873069)) (.fork (leaf 139104127639781) (leaf 130307900350637)))) (.fork (.fork (leaf 139104127639725) (.fork (leaf 139104396091621) (leaf 132507057823949))) (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507057627309) (leaf 139104127590605))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104127590573) (.fork (leaf 130307497500845) (leaf 139104127393965))) (.fork (.fork (leaf 9298240007368016167116) (leaf 8855504637150434525356)) (.fork (leaf 9298226494919463764140) (leaf 1957999)))) (.fork (.fork (leaf 69826572574827) (.fork (leaf 69826572574823) (leaf 69826572574767))) (.fork (.fork (leaf 69826438324271) (leaf 69826438291503)) (.fork (leaf 110620845065368920025317422) (leaf 132507192090799))))) (.fork (.fork (.fork (leaf 132507192058031) (.fork (leaf 140203907735727) (leaf 131407411994799))) (.fork (.fork (leaf 140203773485231) (leaf 140203773452463)) (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462)))) (.fork (.fork (leaf 9372026984762097385646) (.fork (leaf 1974385) (leaf 62129856946281))) (.fork (.fork (leaf 62129856946225) (leaf 62129856913457)) (.fork (leaf 62129722695729) (leaf 111225898279995991999184976))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225898279995991730552880) (leaf 141303419363561))) (.fork (leaf 8892402629997261095088) (.fork (leaf 114) (leaf 242)))) (.fork (.fork (leaf 7986913395) (.fork (leaf 8255348851) (leaf 7852679219))) (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (leaf 7986896947))))) (.fork (.fork (.fork (leaf 8255332451) (.fork (leaf 8255332435) (leaf 8255332403))) (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 16577896691) (leaf 16846332147)))) (.fork (.fork (leaf 16443662563) (.fork (leaf 16443662547) (leaf 16443662515))) (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880243) (leaf 16846315747))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16846315731) (.fork (leaf 16846315699) (leaf 16309313747))) (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (leaf 2007157)))) (.fork (.fork (leaf 68727597867123) (.fork (leaf 66528306159717) (leaf 66528306159701))) (.fork (.fork (leaf 66528306159669) (leaf 68727329415269)) (.fork (leaf 68727329415253) (leaf 68727329415221))))) (.fork (.fork (.fork (leaf 64329148571733) (.fork (leaf 64329148571701) (leaf 64329148440629))) (.fork (.fork (leaf 139104933028083) (leaf 136905641320677)) (.fork (leaf 136905641320661) (leaf 139104664576229)))) (.fork (.fork (leaf 139104664576213) (.fork (leaf 134706483732693) (leaf 2023543))) (.fork (.fork (leaf 69827109511283) (leaf 66528440377447)) (.fork (leaf 66528440377431) (leaf 69826975260775))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69826975260759) (.fork (leaf 136905775538407) (leaf 136905775538391))) (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (.fork (leaf 141303956300009) (leaf 141303956299993)) (.fork (leaf 141303956283625) (leaf 141303956185305))))) (.fork (.fork (.fork (leaf 141303956185273) (.fork (leaf 9187586568371679461560) (leaf 69827377979507))) (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 68727732068411) (leaf 69827243696219)))) (.fork (.fork (leaf 69827243696187) (.fork (leaf 67627683373115) (leaf 140204713140467))) (.fork (.fork (leaf 139105067229419) (leaf 139105067229403)) (.fork (leaf 139105067229371) (leaf 140204578857195))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140204578857179) (.fork (leaf 140204578857147) (leaf 138005018665147))) (.fork (.fork (leaf 138005018534075) (leaf 2072701)) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)))) (.fork (.fork (leaf 114852675792889672121417788) (.fork (leaf 114852675792886373586534460) (leaf 141304224719069))) (.fork (.fork (leaf 141304224653533) (leaf 141304224653501)) (.fork (leaf 141304224522429) (leaf 9335178535360133824700))))) (.fork (.fork (.fork (leaf 2089087) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966))) (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (leaf 9408965512754617893054)))) (.fork (.fork (leaf 2105473) (.fork (leaf 70927023841401) (leaf 70927023841393))) (.fork (.fork (leaf 70927023841377) (leaf 70927023841345)) (.fork (leaf 70927023808625) (leaf 70927023808609))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70927023808577) (.fork (leaf 70927023743041) (leaf 70927023611969))) (.fork (leaf 70926889590897) (.fork (leaf 70926889590881) (leaf 70926889590849)))) (.fork (.fork (leaf 70926889525345) (.fork (leaf 70926889525313) (leaf 70926889394241))) (.fork (.fork (leaf 70926621089889) (leaf 70926621089857)) (.fork (leaf 70926620958785) (leaf 70926084087873))))) (.fork (.fork (.fork (leaf 141304359002361) (.fork (leaf 141304359002353) (leaf 141304359002337))) (.fork (.fork (leaf 141304358969585) (leaf 141304358969569)) (.fork (leaf 141304358904033) (leaf 141304224751857)))) (.fork (.fork (leaf 141304224751841) (.fork (leaf 141304224686305) (leaf 141303956250849))) (.fork (.fork (leaf 9482770506747171700928) (leaf 9482770504547611443392)) (.fork (leaf 9482761497348356702400) (leaf 3187075))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3195139) (.fork (leaf 3219847) (leaf 3227907))) (.fork (.fork (leaf 3252619) (leaf 3326211)) (.fork (leaf 3350935) (leaf 3416479)))) (.fork (.fork (leaf 3449251) (.fork (leaf 3482023) (leaf 3514795))) (.fork (.fork (leaf 3547567) (leaf 3383707)) (.fork (leaf 3162383) (leaf 3424537))))) (.fork (.fork (.fork (leaf 3244315) (.fork (leaf 3326235) (leaf 3391773))) (.fork (.fork (leaf 3490077) (leaf 3522845)) (.fork (leaf 3522847) (leaf 3309863)))) (.fork (.fork (leaf 3408169) (.fork (leaf 3424553) (leaf 3457321))) (.fork (.fork (leaf 3244331) (leaf 3326251)) (.fork (leaf 3391789) (leaf 3457325))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3375413) (.fork (leaf 3391797) (leaf 3424565))) (.fork (.fork (leaf 3473717) (leaf 3506485)) (.fork (leaf 3359035) (leaf 3391803)))) (.fork (.fork (leaf 3440955) (.fork (leaf 3522875) (leaf 3350935))) (.fork (.fork (leaf 3375425) (leaf 3408193)) (.fork (leaf 3440961) (leaf 3473729))))) (.fork (.fork (.fork (leaf 3506497) (.fork (leaf 3522881) (leaf 3547567))) (.fork (.fork (leaf 3178821) (leaf 3342661)) (.fork (leaf 3162439) (leaf 3211591)))) (.fork (.fork (leaf 3227975) (.fork (leaf 3293511) (leaf 3342663))) (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (leaf 3293515))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3342667) (.fork (leaf 3391829) (leaf 3424597))) (.fork (.fork (leaf 3490133) (leaf 3178841)) (.fork (leaf 3227993) (leaf 3342685)))) (.fork (.fork (leaf 3211615) (.fork (leaf 3244383) (leaf 3318163))) (.fork (.fork (leaf 3342687) (leaf 3375457)) (.fork (leaf 3490145) (leaf 3514795))))) (.fork (.fork (.fork (leaf 3391845) (.fork (leaf 3424613) (leaf 3457381))) (.fork (.fork (leaf 3178861) (leaf 3244397)) (.fork (leaf 3309933) (leaf 3211631)))) (.fork (.fork (leaf 3244399) (.fork (leaf 3309935) (leaf 3408241))) (.fork (.fork (leaf 3441009) (leaf 3457393)) (.fork (leaf 3482023) (leaf 3252619))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3375481) (.fork (leaf 3408249) (leaf 3424633))) (.fork (leaf 3449251) (.fork (leaf 3473785) (leaf 3539321)))) (.fork (.fork (leaf 3187075) (.fork (leaf 3219847) (leaf 3375485))) (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (leaf 3473789))))) (.fork (.fork (.fork (leaf 3539325) (.fork (leaf 3359103) (leaf 3383707))) (.fork (.fork (leaf 3408255) (leaf 3441023)) (.fork (leaf 3539327) (leaf 67)))) (.fork (.fork (leaf 195) (.fork (leaf 90119) (leaf 1138695))) (.fork (.fork (leaf 10200743943) (leaf 11543830572)) (.fork (leaf 12214255623) (leaf 12214919222))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 12482723847) (.fork (leaf 12483354682) (leaf 14227767303))) (.fork (.fork (leaf 15301640199) (leaf 16107044871)) (.fork (leaf 16107233392) (leaf 16643981319)))) (.fork (.fork (leaf 16912449543) (.fork (leaf 17046683655) (leaf 17046757502))) (.fork (.fork (leaf 11678081070) (leaf 12214255627)) (.fork (leaf 12214951990) (leaf 12482723851))))) (.fork (.fork (.fork (leaf 1138767) (.fork (leaf 15301959780) (leaf 16107266160))) (.fork (.fork (leaf 16644137080) (leaf 17046683659)) (.fork (leaf 17046790270) (leaf 100065222246416)))) (.fork (.fork (leaf 131951059927056) (.fork (leaf 136349106503696) (leaf 100065759117336))) (.fork (.fork (leaf 102264782405656) (leaf 10201194520)) (.fork (leaf 123155503644696) (leaf 131951596797976))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136349643374616) (.fork (leaf 100066161770526) (leaf 100067101294636))) (.fork (.fork (leaf 102266124582956) (leaf 131952938975276)) (.fork (leaf 138550008840236) (leaf 139649520484396)))) (.fork (.fork (leaf 100067235512366) (.fork (leaf 102266258800686) (leaf 125356003328046))) (.fork (.fork (leaf 131953073193006) (leaf 136351119769646)) (.fork (leaf 139649654702126) (leaf 102266795671606))))) (.fork (.fork (.fork (leaf 12214460470) (.fork (leaf 13893025846) (leaf 116560447045686))) (.fork (.fork (leaf 123157516910646) (leaf 125356540198966)) (.fork (leaf 131953610063926) (leaf 136351656640566)))) (.fork (.fork (leaf 138550679928886) (.fork (leaf 139650191573046) (leaf 12482895930))) (.fork (.fork (leaf 116560715481146) (leaf 125356808634426)) (.fork (leaf 131953878499386) (leaf 136351925076026))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 138550948364346) (.fork (leaf 139650460008506) (leaf 14227767375))) (.fork (.fork (leaf 15301640271) (leaf 16107044943)) (.fork (leaf 16643981391) (leaf 16912449615)))) (.fork (.fork (leaf 17046683727) (.fork (leaf 123159530176596) (leaf 125358553464916))) (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 139652204838996) (leaf 125359358771296))))) (.fork (.fork (.fork (leaf 131956428636256) (.fork (leaf 136354475212896) (leaf 138553498501216))) (.fork (.fork (leaf 139653010145376) (leaf 131956697071716)) (.fork (leaf 136354743648356) (leaf 138553766936676)))) (.fork (.fork (leaf 139653278580836) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 139654083887216) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 8] (by decide))⟩⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 8] (by decide)),⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 9] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)),⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)),⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),⟨(m.sepC 3 (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)),⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩⟩,⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 7 1 [5, 23, 39] (by decide)),⟨(m.upC 7 1 [3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),⟨(m.upC 8 1 [9, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [8, 13, 25] (by decide)),⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [13, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [13, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩,⟨(m.sepC 11 (by decide)),(m.upC 11 0 [15, 3, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),⟨(m.upC 11 1 [10, 3, 27] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [9, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩,⟨(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)),⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩,⟨(m.upC 13 0 [12, 15, 9] (by decide)),(m.upC 13 0 [12, 9, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 13 0 [15, 9, 5] (by decide)),⟨(m.upC 13 0 [15, 9, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 0 [12, 10, 6, 30, 46] (by decide)),⟨(m.upC 14 1 [12, 10, 30] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [12, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩,⟨(m.upC 15 0 [14, 13, 11] (by decide)),⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [14, 7, 31] (by decide)),⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [13, 31, 47] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 1 [17, 24, 0] (by decide)),⟨(m.upC 16 1 [17, 0, 48] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [18, 24, 0] (by decide)),(m.upC 16 1 [20, 24, 0] (by decide))⟩,⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.sepC 17 (by decide)),⟨(m.upC 17 0 [16, 19, 25] (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 0 [19, 25, 1] (by decide)),(m.upC 17 0 [19, 25, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [21, 25, 1] (by decide)),⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 21] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),⟨(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)),(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))⟩,⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 1 [19, 22, 50] (by decide)),⟨(m.upC 18 1 [16, 22, 50] (by decide)),(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩⟩,⟨⟨(m.lowC 18 1 [19, 22, 26, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩,⟨(m.upC 19 0 [17, 23, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 0 [22, 16, 28] (by decide)),⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 28, 52] (by decide)),⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩,⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩⟩,⟨⟨(m.upC 21 0 [20, 17, 53] (by decide)),⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 29, 5] (by decide))⟩,⟨(m.upC 21 1 [20, 29, 53] (by decide)),(m.upC 21 1 [20, 5, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 21 1 [17, 29, 5] (by decide)),⟨(m.upC 21 1 [17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩⟩,⟨⟨(m.upC 22 0 [23, 20, 54] (by decide)),⟨(m.upC 22 0 [20, 18, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.upC 22 1 [23, 18, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 30] (by decide)),(m.upC 22 1 [18, 30, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [22, 19, 31] (by decide)),⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 19, 31] (by decide)),(m.upC 23 0 [21, 19, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 0 [21, 31, 55] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 23 0 [19, 31, 7] (by decide)),⟨(m.upC 23 0 [19, 31, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩⟩,⟨(m.upC 23 1 [22, 21, 19] (by decide)),⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 7] (by decide)),⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [25, 8, 56] (by decide)),⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 25 0 [24, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 27 1 [26, 25, 31, 19, 59] (by decide)),(m.sepC 28 (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.upC 28 1 [29, 30, 12] (by decide)),(m.upC 28 1 [29, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩,⟨(m.upC 29 0 [28, 31, 25] (by decide)),(m.upC 29 0 [28, 31, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 31, 13] (by decide)),⟨(m.upC 29 0 [28, 31, 61] (by decide)),(m.upC 29 0 [28, 25, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 25, 21] (by decide)),(m.upC 29 0 [31, 25, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [31, 25, 61] (by decide)),⟨(m.upC 29 0 [31, 21, 13] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [31, 13, 61] (by decide)),(m.upC 29 0 [25, 21, 13] (by decide))⟩,⟨(m.upC 29 0 [25, 21, 61] (by decide)),(m.upC 29 0 [25, 13, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 29 0 [21, 13, 61] (by decide)),⟨(m.upC 29 1 [28, 21, 61] (by decide)),(m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))⟩⟩,⟨⟨(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩⟩,⟨⟨(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩,⟨(m.sepC 33 (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩,⟨⟨(m.pinC 34 0 (by decide)),⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [42, 50] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 34 1 [50, 2] (by decide)),⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 35 0 [34, 33, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩,⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.upC 36 0 [37, 44] (by decide)),(m.upC 36 0 [37, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 0 [44, 52] (by decide)),⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [52, 4] (by decide)),⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 35, 47] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩,⟨(m.sepC 41 (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),⟨(m.upC 41 1 [40, 45, 33] (by decide)),(m.upC 41 1 [43, 45, 33] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩⟩,⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 1 [46, 34, 58] (by decide)),⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)),⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩,⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 1 [45, 36, 12] (by decide)),⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [36, 60, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)),⟨(m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 45 1 [47, 37, 61] (by decide)),⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.sepC 46 (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 47 (by decide)),⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 15] (by decide))⟩⟩,⟨⟨(m.upC 47 0 [46, 43, 15] (by decide)),(m.upC 47 0 [45, 43, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.upC 47 1 [46, 45, 39] (by decide)),⟨(m.upC 47 1 [46, 43, 39] (by decide)),(m.upC 47 1 [46, 43, 63] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [46, 39, 63] (by decide)),(m.upC 47 1 [45, 39, 63] (by decide))⟩,⟨(m.upC 47 1 [43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.sepC 48 (by decide)),⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 1 [52, 56, 16] (by decide)),⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 53, 33] (by decide))⟩,⟨(m.upC 49 1 [48, 53, 17] (by decide)),(m.upC 49 1 [48, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 49 1 [53, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 50 1 [58, 34, 18] (by decide)),⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 19] (by decide)),⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 35, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 61] (by decide)),⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [52, 61, 21] (by decide)),⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)),⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩⟩,⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)),⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩,⟨⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 53, 23] (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩,⟨(m.upC 55 0 [53, 51, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 51, 63] (by decide))⟩⟩,⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 48] (by decide)),⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 48] (by decide)),⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 56 1 [60, 40] (by decide)),⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)),⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.sepC 58 (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [58, 63, 51] (by decide)),(m.upC 59 1 [58, 63, 43] (by decide))⟩,⟨(m.upC 59 1 [57, 63, 51] (by decide)),(m.upC 59 1 [63, 51, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 59 1 [63, 51, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)),⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [63, 57, 45] (by decide))⟩⟩,⟨⟨(m.upC 61 1 [63, 53, 45] (by decide)),(m.upC 61 1 [63, 53, 29] (by decide))⟩,⟨(m.upC 61 1 [63, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 62 (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.sepC 63 (by decide)),⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 63 0 [62, 59, 31] (by decide)),⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩⟩,⟨(m.upC 63 0 [61, 59, 55] (by decide)),⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [61, 55, 47] (by decide)),⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [62, 61, 59] (by decide)),⟨(m.upC 63 1 [62, 61, 55] (by decide)),(m.upC 63 1 [62, 61, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [62, 59, 55] (by decide)),(m.upC 63 1 [62, 59, 47] (by decide))⟩,⟨(m.upC 63 1 [62, 55, 47] (by decide)),(m.upC 63 1 [61, 59, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 1 [61, 59, 47] (by decide)),⟨(m.upC 63 1 [61, 55, 47] (by decide)),(m.upC 63 1 [59, 55, 47] (by decide))⟩⟩,⟨⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)),(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))⟩,⟨(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide)),(m.conC 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.bitC 0 1 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨(m.conC 8 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 6 0 (by decide)),(m.bitC 11 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 12 2 (by decide)),⟨(m.bitC 12 5 (by decide)),(m.bitC 13 1 (by decide))⟩⟩,⟨⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩,⟨(m.bitC 14 5 (by decide)),(m.bitC 18 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 19 1 (by decide)),⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩⟩,⟨⟨(m.bitC 20 2 (by decide)),(m.bitC 20 5 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),(m.bitC 21 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 25 0 (by decide)),⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩,⟨⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩,⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 28 2 (by decide)),⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩,⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 31 4 (by decide)),⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 33 0 (by decide)),(m.bitC 33 5 (by decide))⟩,⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 34 2 (by decide)),⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩⟩,⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),(m.bitC 36 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 36 5 (by decide)),⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩,⟨⟨(m.bitC 41 4 (by decide)),(m.bitC 43 0 (by decide))⟩,⟨(m.bitC 43 2 (by decide)),(m.bitC 45 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 46 1 (by decide)),⟨(m.bitC 46 2 (by decide)),(m.conC 4 (by decide))⟩⟩,⟨⟨(m.bitC 46 5 (by decide)),(m.bitC 47 0 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 49 1 (by decide)),⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩⟩,⟨⟨(m.bitC 53 0 (by decide)),(m.bitC 53 2 (by decide))⟩,⟨(m.bitC 53 4 (by decide)),(m.bitC 54 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 54 2 (by decide)),⟨(m.bitC 54 4 (by decide)),(m.bitC 55 1 (by decide))⟩⟩,⟨⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 59 0 (by decide)),⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩,⟨(m.conC 8 (by decide)),⟨(m.bitC 59 3 (by decide)),(m.bitC 59 5 (by decide))⟩⟩⟩,⟨⟨(m.conC 0 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩,⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 61 5 (by decide)),⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩,⟨⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩,⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩⟩,⟨⟨(m.unitC 32 1 (by decide)),⟨(m.pairC 2 0 4 0 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩,⟨(m.pairC 2 0 26 0 (by decide)),(m.pairC 2 1 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 2 0 28 0 (by decide)),⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩,⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 61 0 (by decide)),⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 26 0 (by decide))⟩,⟨(m.pairC 4 1 26 0 (by decide)),(m.pairC 4 0 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 38 0 (by decide)),⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 26 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 55 0 (by decide)),⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 11 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩,⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 11 0 59 0 (by decide)),⟨(m.pairC 14 0 26 0 (by decide)),(m.pairC 21 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 28 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩,⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 26 0 (by decide)),⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩,⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 26 0 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 38 0 (by decide)),⟨(m.pairC 26 0 38 1 (by decide)),(m.pairC 26 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 47 0 (by decide)),(m.pairC 26 0 49 0 (by decide))⟩,⟨(m.pairC 26 0 55 0 (by decide)),(m.pairC 26 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 26 0 61 0 (by decide)),⟨(m.pairC 26 0 62 0 (by decide)),(m.pairC 28 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩,⟨(m.pairC 28 0 55 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 28 0 61 0 (by decide)),⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩,⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 0 62 0 (by decide)),⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩,⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 55 0 (by decide)),⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩,⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 62 0 (by decide)),⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [5100441600,36243148801,37316890626,39464374275,43759341572,43759407109,43759800326,46181904453640,46182978195465,151736094461962,81369497767947,151742536912908,327691245096973,433244361363470,327692318838799,362876690927632,433245435105297,362878838411282,59379265671188,340888606314517,393666775060503,94567933251608,94568470122521,367281180872730,393669459939355,499222576205852,376077810765853,393669996810270,393671070552095,499224186818592,19596021793,27651706914,27649085475,62015180837,62013018150,195732667797544,230921334984745,459649822396458,477242008440875,442056560644141,24430153775,28725121072,28725579825,398961164933269543421546547,58794086452,63089053749,55033827382,63089512503,63086891064,34536232497912903700538,169343313154107,239718501879868,204529832726589,459650896138302,450852653797439,486039173369920,521223545458753,21745864771,25503961157,29798928455,21206896713,208931102888010,195736424386635,208932176760911,204533591281744,486042931925073,490440978436178,481642737930323,552013629591636,244119770468437,244119231500374,525629111111767,512434432610392,525628574109785,543222907768922,525628572143707,543220758188124,244120844341341,239722258862174,244120305373279,525630184984672,521231599505505,525629647851618,525629646016611,31947657316,33021399141,31408623718,33021464679,31947067496,31946543209,31945494634,33020809323,33020285036,33019236461,26576785518,22281818223,66311590000,67385331825,65774129266,65773604979,65772556404,67385397365,66311000182,66309427319,67384742008,67384217721,67383169146,60941766779,60940718204,56645750909,302267762492004626020765822,274910391472255,266113224183936,266113223659649,266113222611074,274909317206147,274909316681860,274909315633285,257312835670150,257312834621575,257308539654280,556419732115593,547622564827274,547622564302987,556418657849484,556418657325197,538822176313486,279308438048911,266113761120400,266113760596113,279307900653714,279307900129427,547623101763732,547623101239445,279309511921816,274910928015513,274910927491226,274910926442651,279308974002332,279308972953757,270504289996958,560818852565151,556420268658848,556420268134561,556420267085986,560818315169955,560818314645668,560818313597093,552017925607590,552013630640295,30507002302834934255472677865918634,379611858025047785011482796,25962752060549764298613802255945902,25962752060549764190503218990452912,3723878398533908715133967536306,35421856170492501987508,33945864616760112255159,295012731564574974149791929,3723878398533908730519345598650,2047355393945470920762701143535250233823430,3367337155829698736959615799495,30506011840789485172599468301488332,311907879299243541086212308,23909610725211147210965,4026765527,10469216472,36780085466,38390698204,40538181854,44833149152,4026896610,7248122084,11543089382,37853958376,38390829290,41612054764,45907022062,129756600832239,116561923903728,116561923379441,411265404080370,411265403556083,391706724319651455163306228,33650680691584670011637,31289353326164871090422,33650536567599693697271,394124871286943072905269496,33945864629959086248185,472847183614202,481643276636411,468448598135036,481642737668349,508035851194622,516831944216831,503637265715456,516832481087745,508035312226562,516831405248771,2525699939344351588937154498820,25962752079892577304348280902127878,25962752060549764298616001279267079,93912854956181651162232986957730965507118709248281,2357267556681259372349974155546,111413072155,101210296604,3060342537476908874384986083613,229719520423821942130184478,2476167837747515523381427867935,1677082984009473337116014682266613420593444,162184964318841223402590282531223572775,110874169640,86178107689,3050428136091370625695794991402,37635807919851809476910,93181881081063554290827707446968378520659747344689,305892768649057683332469043,2079965361398734984301899256117,302263925118842116449866039,19797899952565706490440786109403450,111947714875,422945496262918883989351068668778975220184936512505699266502496704,111411237315,86177911236,11329998281083292239791368391295503768002073031,111947911626,3793195778471064201276532003276,110876398029,3179170265135377921183988191694,316485394453837229310016565284561405161620360315920473466343464008955328741287472268255913036294322691373304476471799,15603912434869313503243841176612630528442759431999459041252043479205201875455745593853,3370394881907063992291770169325968366074583939409851466056967584879103]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 14382556520378778741725627536275336911207197302033935612797679240287386901400143478428027256738474007419352038315177849575042874551850662730279348673671028258864768357979573384069064157900652359970590788449854727655428040063642449247711810830084997482293401889167477199547215529335893679128411902256496904544984638329662936954386136506501462710254718750254998826108785109281025028702300360875500718872977807461029855371984435563707806852602880735950036316546244886273219304566690340257621764043987576695989845421981548884601328080767499441749908850860491050966287184463138839227047263402821984794130943005640003697119227361601672917780599696936405367214766846564608271154946172068029558226999566197968144661114584509380924759848866779057800892877416838368308574323548689073226954529968341944963149305414343873465099535394178026606451161363598472876056122243047216569914236601620975409171825092962034517130088272250789081827085941159100156991179945875387459535148870904973202173188159031067730582057561896982630693408037609003293471020138958362806536356329514630303655498251885308796987743327454574954097263528904293359352091730835811756350853931283656020834738369617774622706617421291362230254476857056363548725499162640103021396314138055127376404654163844964065886201034776360831404473558009516817911512826384800059652732423096102959172279354172770324786474410848133199082181536787829851598122960104871618451234889195315239092816794467704764912108405142268097389412891848256153720288349125453789951812970325415422996176206318114793757885159107754448461457291807064956194273860692018383951723058420054283048616070388762698660993991874094820060883947489465319437297172552085023395880167814687644727040112495011099051599862059757650047236930520610267298212613392960007086291710106765523725211158605978271839433869109555727690512347131764428911354882291347074815983005240741618269819449364149380014181903410136359508645814878724955006556978527309063557273706927016619653386237155162383986230039187683675468698059829036174815173987569989741330395688342793412117396913838106406448799792354790029577063841677674895767941122384331559721578393505485799118585789816885244423590445268406055456547496879078158855076612605684225593847131401941474019763201602104136185682842513661069177922647238365488884221096443254701055035211570954809988128433942577087228403134618076428834455512339678400580284919551039779903937865628912357219114558130164466587907281917242794360919122510835301044687176645891837568881070152161536793643105198286305538838413086031859631304153337719725907240311344285733727595458754421368183636147686876584645610244738799487294643106220542435001388071770822469659447699709809938908198207256604971493269598966478525055396317784426474224711604303784668588253397437424760354894472955673169852864885698011888762188932077814556658433367602952589493687285074762355665653297468982325375222283916205850605419126999660773625964973810776142080492565399103944771404801950950842279979109492930531756263403710208226211293408383574725545254999595487127223826461500045007257656067199046761814324550335941837782024951600031905912873305146889957304367520695152557960504046177412494286212657634123949443974516643292268177682125170858178672730393722253894507026059741234313540575451885562434617122839436129952734517813661956168387268113585104190607603447864452333471986746694927958727843515944938965740020090937433320531853979324770380986173460204266836858186672788522256349148022861477746270682890525681438574719065037962856054666226982701815851802319014585912003539554679598694098580563090449761739172082334799890699099542817276160992094655525008130932159362830028128487552183420485111620817260273805241148188938087923388881120797811873501389914774371567665154)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [139587144321126226558567657786004550357399794487923,16771488997887850175413304761042713006115033718,3733767402735228284338795844223,1399406601705811616492400286812954677154432,51629088899282090330731331624605847751909371436613075223876280,20203726429766389912307142815322814,1355847134209370827120844897446015191421636,114094936773,27599554015103870440135,25475964284228668315065503156441803,461828554846805744978694861,461828554846755158853522127,28383391821032831594864947021143211837951483644899683278251984292737356588,226183371675325606221500382505242863290097807557745744453927059335378730128204,473913975381508598435877709,763345969816034519142784738221730745060093661128889204,28383391788120731628703073158217293523131150785268179787500320967302747026,494455678061052546466845588,362213089491720272475294401758472852007816082185458597,1388516236492808313351990519526440697009063,5983569059884580198580073195070027542184083036997152215983,25475885056066154050721312542725042,15603949496479831975793162601479098804349969983748452734169706160265900138595133330427,220752967127354614689575169924220656510461409255581139867868360334552970728447]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 449769231268740503273047414208781345527278816221459004340354267561015825869839508420665558445892849638632313348437905038917103772746799688382465643540702921277445574034185931246606834152260057909639657793570341911411786553311945095282948239076490169694561608728943542889119829065773720071401356936296784215869821261329178342142167049344153983426448014687792964910761614215953359165722755362085658495429536809814586979903465623474050625343766764680699895012923894926365284684986381262601788590278775670703475280923196127916528708535937482624624265057763212920977261963101062643476704008321072783384003390555466961845647248733246928051924023722651517419592287950692830527732990385481790665574158951074789996353813193906365068956366473017567810830438506254854906555301861918485894169142988639247265977688897446326357718418432736712581365786272700572915921798410865201198800882911031631337106274433052101849864210379258449278220404320947386041753285061632789522084875384593681069879139186760404934518755729723585563673096209080691671836918303449008623772850716251385089795992434437265256821561528979084554222550820852639006484716944633417409937199128375732631432635453468474499210356185898837346040395188926913854358127601076124125060002739615680381219815122271726305127208249839975608600888670611711626378602790888072521765412388700819517511438546847757114682062895511622955429843696901987000184421931248567198399483136395629571130723874083636196922504247369939009037624082069781854003423689506418788387909593041489909811312046283503414802932681255746889441751811758509125665866198893682653345987157656334144781468898714399131242176869771721761792610774578425475467683591508559461930421405107463309006579104659106991541127442830768338505241233185314022639122929199672324443750266351533855918460680489586593887954931024569753860840995763242091530006450991588554739769715967954494392401829236872136725974313988396137093973044483392421181146523384040264671437192641283074897352172351049635046712780420514892071776728616518064099498725731861027295368795478097415176357142807226382546627291841836834155915828745299912759709331856032178583232652416545567936390622180219225735218961591611629521122441410945966700582521026453290488977624123108240990240933568662765061658353327888448564557592363315427333893061886895552000078524838031244850480396484508748511953267684967579261919291658670560631267206016062948546539168272475119667389559577744065480060220073964978685299348719612521434878680752463072287561033325379370835405880853485032331472973199399674164105377277821674117396437155235584886313290707597891191456581023786264070474525655468209295045457614627976087520951218620299766638601122445075632825905161316834774068905167606512142853747199312702935978277753287282767224051250796277926713)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2367220645020199975997378335809,295012731600610359648588878,2060145022143449308805405742159,117296390357397353511685126152612004619517305623632,422945496262918883989797094471754051511703529049920347374219072698,113021457595,116241896636,305893211515041635553842372,3464769506390412974592825529963520209449169947816626427043416976037093,116243076326,93912854956181648566024995122782356472755594892634,3464769505385684315214770752617414485467778895329624343789024075224498,301056917940763964056212916,24989077512599129068293972283921850,28383391821035844848897219166407468863813086422545810351318289855667934719]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 872273666779657425097743761881413163777871041253483670415457505425223803704481137967644212804742252558274766071802279991450190628225292502395456540195109527115445987836717313366016264946430402747684903233041702321952366196848864386790586806384546624855938201598802157473372836693631273237359896935364359491837166150091258521023201471379874131320914333548696236221523828269934914673416553820834897626389584639365449185558702289330125060479275755113966319950485089379713477576180431340512708818999557139555367984234799063389662651641645364652142093147331884022861968068360210295247195917784695453616630892588577154637971686628905038475666486259716290144737608866441058172803817468967632083317974846136040519205387091070465094736132429215075642710872705167891192088525654129258833606931465252790316779591793849698354454227472642666064564468553721381536558633483952876773520240402483498246185533852574164847636033145567174220150643849519901858316802765943206872132756415384676086264549530473196407026008606641314884107247080188015265784448888841299002896008985479566708302593651681854877319565800142290579274038066162552267722698352910627043092843907659992946439109801779474112907675091058054188054682468045254327772816886852896186107323594414465795114346191498376445683311781094034476700092130867668243448324471015431240758631151495216369515688827356178660472250979689833018308361694003666290289465600290462829903682681623193176785393411216424899087178568715534287494994385848500489721285198085584848436622713495699467594856540258905723976191372059026301093233345923607765672806367082644336545684348888341114544413300264143250506482462651835277888249891880685263387264417131396588412713625971077348334359192511523825287562961425138886169492937688167302922083701751838278946212175289100189559872905869860675149491942329807629441588706389957338105306800167710365221552379321007543165485163839108086284547600476900700404544186204645413287053249710823383117177570085298916741296987707004932331587310339134704571986412839125160564438574434305573848935771825730073241949454421044625760903573073515442277388821161234901267634319625157020167921127946312386106257179767902541086847840589067803772069447310200887751526864829799353078761792786529555351711374151133943774134703017587088399688290713482629761559368219739614505220371104690559407605073451358529728040654077803386203548934609203261773695106131262632165520452707509525324785307815590119019973468276011747408169331131343840281826949998268044386480258377517305745221270868233983512713847711591479121971167068658086848555706925230625988252995089734439771308745787147964113829056675732073191478823299289624609748574765324084186755607149251743094457449428947361921460647642927151548523694685537496117571721588574258436973785991021057595608340782730450194413)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [422945496262900917384615570387866599078001453857507775189437290028,461828554846805749273663028,85080409585223917500413821525277939253,2228553225847193157073919120953,126291426936989628764777006963582244414,85080003412094492778006339007473129026,102823138884,113023686215,102284432968,3773395991840173693419877045833,696981374102783336584288512231770890442314,696979375635865440794415236090395668846157,478750269027835068952155726,3819501137640592976,308308996272128136585090642,2198811231504886504404969625171,113022506580,3783299521305122794240196154965,470287788290532664729212505,67797605706495997883648211980384343646,24015571433298488652639064568370783,302266581756288517379790432,3723877189608053071708579173986,461828407236833154376341093,111948764777,3050424501049752422387882792558,102286005872,111950075505,4129922732009881355041239864946,102284039796,3723878399419406515654096590457,1881880445346907620353327535740,3773381483992360453135567820416,1733320387077744297390018795137,114094806658,696981374102783336584288512231770889918084,3763492480381408740881655830151,302266581756288516842919560,37192960000856571287179,37488324078818037896848,37193104116044647143061,33650104160455031428759,36602664210315653420698,30830530399284500837764638853994139,691536853797654052926133066183423342974624,70456386216624323759461067773664433828,111946929829,372358007887384040822150823,115170383528,461828554846790351815906986,3050356800613450062417428125356,3050356800613450082208637425325,24177890131257704209623073411110576,3783298311641415349487571769009,30830530399284500837729454481381042,479948568225676996370372277,3733781910583041524623105070775,70452816175774495827795735522111002298,101210691259,24989077512599129068293976579413692,479958604479581744309409470,70457359891139638563532955323616925377,696975387951878086046353748768250269406914,3733781910583005487027845076675,3773381483992360453135567296196,1938453072505124126963317885607733932201669,696982703574227489305465605738508566009543,114097166027,115168155340,696978715322273227601225813210044405651156,287750321236822341767763672,3723878398533908723922275440346,116242880220,3763492480676610742045980366557,115169990366,3367345621852282965716307154655,25962752021863695313052498836362977,25962752060549764298616001279071970,102821304035,3763492480381408725488492254949,3763492480381300654491941312239,111947454192,113021064946,67798417171261757632956485501488142072,113020540665,86176995066,696975391846130442926711734429538193643259,461828554846790343225612028,249922448552422044946299815446302037760,696967412583903376551116235834102146799362,3723878399419406482655862363907,372366714822651027402135300,5397335743342004957008384139956039195459458822,388084079850297972158830343,305895129976429694563030793,305893801864919384413312779,34831632655246777521933,3050424501049698372594478257935,111949289232,2416744296976998214634350712593,696981374102783355927101626065837685217043,83086648750900355681845256572353124117,489630011036498777707058968,84415795448678549124518348053125011225,3723878399124258614864468776732,70456386216624325530816945786311743264,9317956058027188911068416241286539404453251273538647955236,32470161148251430590246,99063207719,454574999821002989960435499,379620269776376397172643629,84415795418924466409405199440967669551,304674690433802035743037232,116241962801,85080734054267234404707669726008055615,37487062844420294121281,26861378024972473800515,4540129834176255813,23909772878986988361542,32321614270791040505672,37191986873674107361099,680645826567375713745676341840716476749644,295009779797257605867542349,270826244341085788651362126,3763492480676610709047746139983,470287197922664710911760209,459410703171527897864083283,3723878398533872701722326570836,25962752021863695313052498836494165,25962752021863695295038104085501782,30506011840789780536690616122513239,3773396000105323967916474636120,25962752094399687247816819125557082,2515784337298990773605037184860,2377097571032919193560605726557,301058983453612274676864862,308312538371300049725101919,278084522940498861035820896,2387030109256474003178350384993,2466258271770738340771894335330,2278072040624486938961631713123,3644650234838908650420291540837,85080734133499024581226028607584114543,30108185147923100735344,32174472685761461819249,33945288098829449795442,27451890065298370402163,34535655962384952006516,29517817271173190391669,30107896891158669956982,33945288085635041662839,340930363831959589640279928,442483380261475680100226937,355439244482743809409619834,423138205676134613663029115,253902021312832249476519804,1257898213499540007081870235517,1257898213499503969488221247358,1267801729533547841065361479551,3763492480381408787059264886656,3763491271455481050856539723649,3783298311641415378067089463170,493256788495342665231177604,493257378863210619048630149,113023031174,104430278535,475112864947218479671547785,475123491568991181428037515,106580187020,489630601404366731524511630,109799380879,282920816586825336115369872,282920816586825332357273490,282920816586825332894144403,282920816586825340410337172,282920816586825309001848725,282920816586825315714275222,34536232493508948858775,2317687329479273195238503946136,2317699420803901012157463730073,2515777080644479543923351164826,2377127796244516953130891155355,2456355958758781290726582589340,30255578934535570724765,34682797512225863112606,4863988756925355937,36602663928806581245858,20284796639806441709955100874315686,3723877189607998938343701518248,295012731564541987458783145,278084522940498869894191018,20690375489098812203661616547043243,2476148492572930182314990344108,2317670402009041363447322449837,26043881732822558899625518589286318,34240327906621554661296,32174472685761461917617,37044413121220783445938,2525624985795799388758018594741,308313128739168002200246199,308312391481982578569746360,32764300128355721910202,2476167837747515523384649095099,264782796933714012697237437,308303831273901288814614462,696981374102783355927101626065837685741503,696982703574168056086794574960264981518272,1399409259918295420372155219907279434946498,2228558066273847025726294824899,3763492480381300689674970961860,277154422952952319775224271699651991495,5709649634589860699391478786239914146945472463,3060342538067312729345789695952,696978715322273223973710376501422668945362,443691420259010822885677011,277153449228916991009379161167478527957,16770857370669050256152377948602193532389824472,2387020430027524740010880538585,3842681951956134581177951197146,3060328028448395935792596391900,33650626648388334131165,3109858921414632362678089488350,37191734672094974875616,2047343430893508856518516177117276456228833,26043881727984345999176293940336614,27599608148458812938216,19148892559436573398894741836929001,3050424501049698372588841572331,696981374021624002115110838920198847862774,26043881727981984815934859117729788,4040787420632753455921579235326,5397428303469526508550613656411471196733970431]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 32389272723019804005852978920857764025300592226818523657154651952577478982494841446769150866428684735057681795414495911283797500187010882582051727163990772237601273013852112878633152069128669326938206393636829841024223911213692929630968993898351372253027395869036546215676122710259276956060824109429713698590159540768122729024627555627238805327804876463453140290833242779357828774817676562090143739326160037669024312912769507053789628760122873600371962397148691093697669333556944410596211352326540459747497489989679445623953449163612621261025823517476995677360343040851550954560661637998181298084291668356640967639830178390552779367510973150828696239926959818099725084786412452257068407463020555257489608141607062140162633252746263689344675858202950196559227529014123261135399275177295658194734416723335076172060032137080608365525508135128113387023904221910135502995805776991615339272621936009861229249244668945834268491550211514536684211501573241861854487278567979031840950248999846333805896060997948189141206954371814258165728541679975874824279617531091185103231564033202867570013684173757336992425335830484072378841146393253564238949681960942596171229524896189099545292485569870128828615400869624179319475961312487390915086947757394567742636477545098828914038387720120963041473409126214532296789368337722773232076272298073492641276953793456346162947122711130666123666087534314302861894616832171216899740448502231181104571819996014984380069574309051549860857060471898991742366809218341696624408293265286575743808835283060492597644082333381465370165863692901958945579292081377812148369768659883857991639612593121392335121869624982058565933185142119031387238022358736663600614377939032986187989287184602596431931398755727477053781949104080277946683263881758524729206077025674412262449347449218403708607870438569288106577960734429262978141104837824346196437181106490615970676751992857021103913596053460708367362931026663415695987779754280365146975956011172890324515225430354324469681204292724055201572171999438870742855409440791734931859777458109927301826967576252906123035877179347457546062601040779844716921521509240415792678003175249021890361957876690595251872727133356789965968305210586815448227666163357687666306855428244969752420264482027511445473039410535190983413364599890702544709761969555383005717134296554388598741922448909418234299201030158928534721379755196985845746406377192384655031886784583555841937028946559149360353698738203269922346284509580584965209248971112819122373829107806063780937711758245951320251064112966890555815167406501367141368336109868834313825866717149116863368727518267846830952251725696419718798846583748271364418477723695761362116179051033004298928717943541464676499286516415261111048539356951857148880778342660992238988594603127683626437121960320951123105463464236152336591338898414896113483308258837860997645438075056466211277976256368943031596758771644140519049708334048409615722267842756549381079750470447458937077028183899812356982948415309325423999800125381471354712074602249197856947498036624175848361589039835447793405791050520322887389799155704063251719495785176374958502227981403921042555371630874103085294402741184982115834785942920798510933898413538918228496059960999087752282979794766826979938285084620069217767877806083543852523570714090510021542418721740088987481543161514823055964587210571660021242286102696250209839157446742461024128649120546659191708508801163231969589447346856088128218168821046381064227630184350939419747336941175351857470756416304845808200265873463288847370526279032289537355526068610912137571321777502571034150277653913383241086487537709353344832889399856843634817389448102179953629696995845233530131547550883806476600538476492420393238881860550935000684578327032187278414414673630406160766764391259384350484544772052916125040996072985586328524999902924765731936905488858023927759412)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1125473186273193690495435806302118689965776031868655618,9219876341950002712538610774481967670696676635023635519493,83086567542033778560863185592665511946,84415795537766710180801705832625772558,4107742508908419092,275661947511497510402856982,696981374102783328122250460749541778823203,1328615238961551985239942905657546675787812,275662537807290264305571878,15173045020098098819350955460073548,24096770406033785638477357816879185,36455018197933184129107,9220451096103564276535734445806229433576042059053197989974,278082456580797866662631511,34831632655242214119513,25962752021863695313052503131854942,277154422952952319775224271699652515953,2159214076980512723448901605490,297428959638095568348846201,696982703574217583366856150860193460918394,84415795537810231953065727845861922960,383169562317026973729444123715090951854498141951957138,5665069925588325581724286560884501049091496084,11240887867063642683024572968555576853670598815,85080409585228759254296400410623383717,291386101481428528154745002,1372184672503469469728330842999769879419051,628608254103506612568437919512816461300472569293975172124856490160,516713542176878468666013457419403722997683510306693115406431951037,696978715322273238481558189741706977777855,10225193418219527299371861103900852836386578946086748231892,28042438110221288937686,3549179592655149272,4120019202840044132796371835097,3060342529211758617482721499354,227305653569584767202826460,25962752021863400093072132722432221,272040040677724198036314334,2347411190672173416829020739807,290167581445112009000786144,1328615238961551968310701696324841292634337,168822178809387606603971444087015479523,2357324384901662488107598420196,696981373615926269470915442552304879704296,45676966728519847455252540986664868638207768664300,11151407181958336186810037569266269074692446445,85080734133492979066594167933251492086,261155133526676654000478455,461828554846816746537982201,123626479682905264308842688850356738299,3050424501049752422387882268924,10142403264401336522611082166311174,691536856231969060364920366684918390987016,273244834714925284021344523,3763492480676610735434146158860,3050424501049698372593137064206,24988522910625383073479552463051023,696975390548056228293004827296912768932115,4050661917871631396599383660821,3050424501049698372587767830806,388084079850297963568535835,24989077562165678022353925388409118,10142403264407387126731452154419487,3763488853161210035830299433249,2278081712621339666353735014690,84415795537760664666133792166649665829,17525824341162468728607610947967272,2515784337298990668047894386985,24340010752750362402902629859858731,74445774203715787254945616538280204588,23909772878988867475757,493260478438632557954406703,5709671416650001251754816520731342320740636977,5709671416650001301324402345147875537288730931,3763492480676610709049088317748,3763492480381408725489834432821,303470489178692998196304183,3723877189608053051911195859257,152367255374054305724067777887879167391407429327164,2227012519653604516969650643044061765900605,224882634734066326877935934,36602664199287515420992,696982698705854903084097495608044758767937,85080896432393560500852723380489984322,3763491271455481086042254514501,85080734143402538254627161077957695816,3050435381382074904257051629898,229723357652873638582655312,32617194543530491058513,1802636566058884298466207144275,3763492480381156539303864473940,44214974365898902536844484252674918008472383723862,5709649621959030277442704766348045897815595352,2387032521352242679496432884058,276876482852898334854224219,305895130138592277502957917,1747775317402065267490605270938613531842916,5709682287072412713669700215611147825574091109,4120019202840080170391631829350,3050387024349290319090063153512,3367345621852282959114673985897,2416724952687964710671736805738,2297892374567020304221400701293,155537363828188414486059527181126277487,9087618902005669670419954672146801,302264220284781517201021298,391706724553847431879596403,10225109599637741990550980380364518357369782053277582629249,305886127208633388045310338,2228552017806835285576793921924,25962742176372263129407868882131333,25962742176372263129407868882033030,2476144861367676229619079420295,272040631477986096472168843,2387033729982914386746694343055,27452033920970023082384,718433657341229007581620692726133131734822098745104786,1252388663185748384757096466343256909355412,295010370201167567222086037,17688063810948987238335169693424023,74445774203715786664649797383481399705,7871280268180495839052870839794097054446156415294616312245,3138931042637107399888964404093643820698946313427659987404,85080896432399606901774991719746804176,3723878398533872664338930375122,25962752021863695313052503131855315,34388009943404070902231,33832128924828120125821589575047641,277153205770623905612335743204943075803,3169263123504034417097611057629,33832327020619486815331351280916960,1355847134777367443422545735080927913777633,308312391481989175639513570,10142324010852117916111627854060007,3723878398533818590357076351465,25962752021863400093072132722694634,3723878398533872664346716019180,3050424500459348492647939054062,36602663981589582617072,3882326258719940343936451811826,30698553024673011177972,37488324131594596030968,2505892904176652344478271347193,37340443892473248225786,35126834603619243170299,2387032527107626843687949638142,35569556421802632583679]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 6936591456828796217745221790090385141605324327467089162382246430888130417843766470822308554026367999759233043576962270916470948144206709958769205210674078618849562238815537475757978117068241671786646901026322062973694733838591848399313584492573047796300463900993342993154515377277552593211475159045292605039629879697942921060403572819780171945366658184269913653034740875052383770873680277919963201840793900405699836251701341284638266606895400231154894564259484238320234124756275858702096103037166220312617477378053850273006682004150360020287940818725802593671391939111842761630324408357168964949301135646909557228858312643020082629068049127463901754398653567621461381930895151638464929552461504042076821519355063053400744788056426064682935705789879867728549548788662136469116104913130196968244340040386373845031827625168340432314480375760180156482551887647311191569925993979546769383311589999355743357480711074686330844862462571662935771406996826499361072460413744578293446389103007822838303913448039230272081630584462320468166541624461807833034118698913420427047079511512416441437504357970894878282740755970166560743243696019316423654149835414179373196119447079993815916092959222567508790069476770255240186929697479987631767421703501929303995087802350324814906636319741810262964628438755126080538935799736940575507589057050599101698911348082735221560161844833853667633446814560715462603044643286279823445503267086947011223098540028971505690370878062390680296455877718611429255844918734953223468801318507638572360636477572308767345330071595937306168933873819705798457562684378221567770028459385711299319169870596479510617555624731623360427881953743589093708576484596114745379981088707015194130659033900095422545598421856623653781328001221106210187416407469019105214342617262326946368484737954860527233646926241681523375202682660871348889786326621481988306384006887090883513492714976462549713624715892556238018712632838848186896659615517606602853478877628276662762070804043177357312396344705337604260740558046971762523474064713035523403441663445692232980986487113439040918351292724905861164953309341355151311103746622156376066474959439037139085376234102054023382760868714432218353741600052603807973066571233422298614198386665134329018563283983130558277808252086602732379556365993120870525374638126370199500561722896286730382480589973539671090958592070611351743613165227925523119559183527145994831101319519249050358493984311030217204931886764856533279753255098176122211374857721334404350363067630907680267323201919485187308895908235119823854222877973987790663490004172737085360086514604562230634608976136455378790913400654004651995135073937254676452709149619113627544510554296624463158999596736721282507341877974013388395823864990770557219371486110881628274382194138868852078291687783597306026122611691231357348730864861321504804071050045942497249411257794450759398263612950652537726116877892090960770429514439826681406107514704732478517354072426536201149925209659103213826435914999032687521669337619810929197341723466547681905567702464681923889123991364139859168909689658590089704238315250113370732323346413176810807908584547130093126890081702258053634670837585402954124251885358564477526813532905161553416383413685883176319125992814051371376120353125087862263729268823666473559991228048417179622155058489738376960502082955076589112848231227142377232441105626476427222327876318480034951018602013571367733407794774079228460905966395492753895133093851447872)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1802636564730628653166572018176,308303831273890294772242945,302264220284781502705277442,1238086335986419210539542813187,372357417537512892522469893,272040041236183747312163334,459410703171527889005484554,308311652477198167364377101,291384329711228145885452816,264782796915679820830972433,454574999820965605759785490,305891440501511969968036371,2951402603913293970901254085140,10142403264408715382376749642062357,3050430545678850495533756324374,24989127030200700483504968248891927,1109328479248702872074074790424,4129922732009214690340228733465,165508034338067274143558590414060198426,84416119848346442007512538612875172379,8600633083084024112648552952437276,10142324032618538864017868066003485,1312287004208619690570959140802654656469534,33832327020622881016240913838643743,20608176124192823071773857920719392,15091123008167146522075523541244449,10142413167922388783509220015643170,9087618921352024811390322480585251,85080409585220290722954977637754509861,170826325554774173964777024070156425766,85080734143368688774363780433075673639,84416120135610193864954839932163856936,80427868191265308566993721445680716329,84416120006802767036113277992681085482,85080734004719403193737504735049456171,1747775317402065271117677877687680408787500,696978714186309728532488657483610155031085,680645826161777091258467349894991757744686,696981374102783355927101626057038639700527,45677100554759139857366927513655949813361406057008,5575801602602520441315007444661238847437478449,1248192555934793988723529972610682611881254232887859762,1248182324174529051580930222212465619796093981994129971,63075383566513484944581720876392056029989186905497731722254900,305890702577699229794441781,1034582693024457573763703387340274967190073,691534197289090749127813928426111381805628,2466238922018766147526603741760,211586961295173613380835907,290169056337936986563451460,10884048715314325628372677193788060953799760456,85077488393296385530404268844738583131,2228535090779325331316591237759,2228535088418015971499210840764,127826339899572243866769536581271942185868788295168039980456905493885510978441272529689320,1904777179919931547478382100574770363835570712998349255167031568217221633894423328,1026778042247418805386389363642544424879548232413130924145920321521858942191444183743019785053,70273440438483707793428855566925769327917021349763737889891290256471747893131056522863740499455286157,1047148401221539604681071917494639362168161911536181663601007502374737061584091798497037032397,696978714916070380360382073191302124805071,305886274782577214113618896,15173045035815905433875984374504402,76006203565364836368431147613262809675668020468694,658865096222845407780812548068618938915799,46773717442707827685608928247306965964944897678297,85080896283814154106021377108231068634,2060180080992452322434877004764,2228539926335264039821157899229,696982703574187846202461666431055875578848,84415146312492507355898273542662560739,281713808976379604833344485,15416364608281867225941056737024998,568767850438170319797345272190549659499526152815057897,155537363610284369580235363905041013739,279289906552890390252821492,568767485062760987071615721272968995829451061938822133,2228560484568226127152182828022,1225160094415730276641298284383927781596153,11330085366116235804843999895970927087816317948,6228777326620066631318263294731726888949213129535814671359]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 544099545301697197447739716583144441230254518323946143995207803534589955434299944261297777060985981519525365882041753856515970333241581429790551844526099309222024072501201740303127803422940782887831162014046498708682758363297970286858954628064449318318243213769864210017366544210161730135487633411101151220096629249141745668388666570708566983594985648860257340631552853586174268143081747929503658006858203505856860577569611082526553522948485699403966633873037413976790864680204237109697001487802453342255245292369884019781390559217172432780020094057724962087479869923081116581783652437678303129638777597813830293161030654003059936079047693821368663050811292728518167448212185338260277613507299566588350044537178694781935518205904826535607311227052655536660376905052606603684462583513897691601785052402619379978803969328598574335200510066551472898454786262022804104903643794908091236517687670319014223335375953579703187651680077486856943168794527636236396332568864331036082701676091796941132806433599806808946543288581070019273670032020827378613974063902460079754374208227602736806027759996979611937599510407318586058651100548219563686927155447891686514313772090464982399159899117040844950066607269111442888025737717858970295559115101426721417073102665727358159969712204592899428983523255813647142868360737701985049139650243358992307214984707912908702178972748966127598613011692049738604527384920029626794932944776527414370509404257443353234628700423282811715214442571351459157308696384283708100468685662210751631939933478350188053878964872946925079455136051883720739840385987111632711398858396836437731730976463308707762915667962343857663848236880795575874622695902992701334328279278452974356431025844680077210091245598224081163079261920015626883400898099122162632407786359879971864206200507847773664784412772077325805089076213974639156950542838508145331724518010321242544342194285179283160634959818717794687444784950571069127365412269400564461039691724830653733858991506081884415143341058114712076564814085633760361295052425560446581595206388368053827215971888057785712823710957282852896347709823916400129511905742223515365649540922699867282715650825088466628930139946416606304392407498293478769685621383369136531755900286565904198074758900280122121206059233872431752868551332260019748853034224381503915460748531148744307176487586825123591013303164054082292667458939942305470575122458429886273791924233472901299767277754216091993510053328939118770750351694802574407283568078334616901519340744694019491610879954930199553124512186710917785618910931350572563484309245428372043685962313495555868009046941382409843841514974252415414470887641881625958753889304474082918855346546071964785799399636040704347337587585699917582356374360143682564717444241226559478730485867297020564732649180715138453107688995987454059371166134747460200299890937699508883934605451123664245133465047040586774981893761144452976704795990866477604580312748123489288815516232914280264404069287784863417926102129923845504576349153796451892172852706923287692691202768184498860467647219881054228836666005699221302473010382705459936819002815309406)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [370280310445753356052504627090547028926639501259562786621045906451,37191987010030463196180,1743228743095197694121862143005,82218566838483659111018060881619528115459580435495,1842262738935684133750389152809,217134685140641816326814399432902790546887933238830575484651075449824426531888,37488324114002409987129,11240817053766932552597606301681078565819030589,37191987108970669972543,742370495551458597172830025657549733504641707201600579,760352081124819797236998434189878218320805563378506820,308313128414886849001102405,142243623358557829926162943001772104775,27451853801176330837065,204718312676495752854967586570556578893,27451853801176331623531,127825732630276080546728961571512008927547016188216167214365215404108422301551442869001583,718439502723221346040148233914165795478391586576178552,168166490389061856323753023863194557820,1047155863073544566933629253434791822556959362836409537839591499725786501274772351696472284616,419649867103310531400002102542657732717638139066925446987450621398,1225142812748023071291979882296682011631079,1383075041367118297153036999945487335988716,217135016370523528259793979405432819580603131111695027868891868002906023435767,284121477454383237738667513,37488252056408372059642,6228816243851799135053368854402333935837562636111281200635,461847149182795861154799101,208703887253571148817963906608468925950,229719520423795541232426495]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 34629305651931338554754057057292352359983756397885238567863254152330216778643382201096454787106646782080931070187517463153475854038476537146453854029989147908635568671402089018130916112213411460509014912943387821065583168025388498690325112992066540893174803553768541141701298277156659702949038483672672788808452860493357909644430959471086348579523844550874946059648828384254438369669286262723269074050263216027813764860257287336205056035960001003656646489175914193699439336597499721815800309333979764532646628926819301163137541389987943351036056388788238127518126527877488883406152681717483825416750625422015788759999705154998783605028715783177861528235809876467912233015021690884586623732158811692993443482489301602621850902321289122413743376080210661721965495196342047211271630220086961668191554994524563742547042239368441790169730933890392296409075361416599379131994051427046523558651875178467568743390468146650200092759721094490908465230942790154272643756505591801312468027398824418473800865793242885374461656045145299189232522329630264468897884010000707519173931741719667980160598040277758797058104464805936557294597496473168057771989330328142537785318207369394136507314340067307941506348397781500279989705233129667566309789749970620054329208783921363182626488541029002662706169504770834558741860503990293976046566099162039610013574710933082189101329705601858089955703205006818111383608636954173477276382717126599293848560810621514819637089602196083005512476284191116705067805339630043961292726346318682199384533565068332931309588545271590676259546356473338110622466357879380406739176346950706392298600087233899028930147505360384128229721406749782488316733880660189597430766240885355629913765273676473318743554460201484407111022278297578781312399222169287224058220547399583920736496268112901752239926816363003022196112134066637219444323179335415785730303988853492441280814567146966104796053471531570586429835508997465224879081763947382142633913723774154237844435634325441958233510748381752305043719218734757458641720533772744388763466943571381978198400226706933328779229258397226830316108843540023668482109471508345113406979338032099130233788306960136833767786104042798778095503725412832934701372768946171623212406641492690505671968108154147087776625854681105600348836481936430312034808767502242915848011297250961519270658016706807980894605462041320919083818855630332359203683777823065006795692169040466786985152790804960644350140396809524179367413626202039256962252337861414604190588181728452556819483959986761462024332645387731439997322933536957518729571108495266302561613984287140305995566170662144136757374167833333092883810451673389641184852497725861798183171305169865987372643777371784691304862717454584968975359859723019176353647966476286328597131089407801038803633730685061397975855697560643267874634609469373479378392547403145627432195122294363540636325093036364438883082294525969)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [28383014287977896988297174170521762252204841246854138974452391098561863419,10036424363886874393820903817703508258015878918,144903377384701614801874621962836516618,35420847241015636303631,754362847415037727835102568089451921654506783480520480,83086161893841705527490742045755350830,28383337861639954922085574313385675002688576847668123577978745530597777206,37340497948865331535674,9456506946857326146313468636504943872605200188,28383014287976290001204078406478015755115951775829514052786190346307247948,139579116047406249979484643546706714410000672137037,10259567954076958505629993733691843948379316073,220049883060762597666365290,232513653047101767689814761469094136904984192728446815759639073654248970133433,10750249681329853078757932249278554947570048963,48414844999862775698301851514910029381771642082230891517255647,82219369643532734730511094505821368580840630198260,575682211523085081222273237280574755739853533257226401145218133778010860921390245651553512406064297615359]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 112001946116132633851185217817040645041455257363069441279469604796005504958735377638536272507576051896113078723401584064417070106155139232113891766658188410130777894478477846771201622555622972713324626271264328296322095162975770843077743082753816427624105688148506336314218647848928537776664331677009468352981867797186855262940206081275917356947966331278465990462179294824508960966181194736487436824826915359293282868518013643566302740491513980520246581921951060287668133559246985111808171530228943793206721383044743068794936198686209293308533850092685400038123395206464399679411071927070388379576641246139032550911188697903765854110630939063646120735497825615905785574611023220422354915116385289440892874407185337430105777558807069421762524083129340388723601586822557900486742159466488995861499194180682259344466845037144011488546917216951072646504693998551786802940141037789743802994459838550345179937357693571500873606050307189002180719744633254150020597648562067418732296475272827672840027704510915047876112035995935957007736304631743844417217445123755955369468273272248441358389808804065562405501346628584611882868902306627850488294984957330744558790766562791360965161957426848734544091464947993853571596045329688625103681463917869466919739051293261786871077151636122926794673744176135671935703497510445533044842908841026799020111359832954061396000283178402465126865076515456406109013094359302418237895106981086406135596080133496894968620809012746379746869387331983299244153812557509206868065231373223403305080272622473824850595744077873100883791436666936246537767179575675263984426801106441274461420627604128807741704763244326721112439088761574665118033943925535324243521182484086719957198651328788322329759736217971031447269478319460274411751143071746841247208168101575207743347540718338625095633526811779150625413846707991774081656418233228861594074789084454415141531440086437220563990569929186113017895271480648732322619517877601099938595293285539652987844802452070781004274201168624472674035166616720863169724524531307339590684472455758705868669279777739770794099025361003489533721014850502960160192757583485394872093248364560984850343264220013636957773507447589566615968280355563394137953672959057607026346081592265718675815862496486686736194506868736704696275517765806463999681466793484209617405535466089575923817346768832285112987434804022381483410657861871337309043161806292872177469027259004259058255528715441381410370591760168176869751781282169791875844632866896139148230648476053128206011475174001467210753568352219636203414255409131954738311757272437143701336301508839375645796173167610411311024524764044353765585317644084212466196725938441719011870987215127004098098128101764392434579289961770187780156366264376467470744440236952178282338447621859112003645658071926013948692554474527323224918122041927281724539158970168959191713584603977139662561389946181033663764955456996085)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [272038565226472660842094675,1047148401221480312798229374053418602557147679846998279912808562765495642697229534986611990800,8578239711261468840264199813200986958252601759683787477252065493992121403288671929782884719403291,10304702164991035156725125017772348,1225149458482284471901965798059510282789183,28383014335697930885123214140584754036891091182004109628574652833880351115,28383378301559955648045266313908305532134587303384757388837467186013151649,168166490329629850858817116838163063205,1904761800730940008676325194853827753919634152025198629806071998083009056600760781,305895277099938745998320079,408133343948129302472621195631892669484103013579253103132831818216,748376173340405926489732154560824362819279495309763052,2515784337298990780202106954221,2515784337299044816800565633518,95651841221535680702413128545679466821814969000883606843619943225077038182924938499676270197681668648113908164002770394720664447389289685503]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 21119293274878195339264775770193027319915373864571079751414051523034436882419732721707942521135410145011358546802469876914656928747160612862127419204807770947172967903616656277191065080250671106237342913050209017849514825864635485235588101530177688415627960471093059496269675275403599036931841325434354959894153803809756862509442276378375972390147342000067748104181601376632340658958080145471493506889771211903431549660781133762781376588998056663930941180074105682203959678068844318196131376334063343234990678906934222888438424939162121803525116435260175535484663623309186305377727222971865990368522581554536975135176362697602709986044787313749166001057071832019234416164878119313660665383467482461078200954523770649284946600760605421991485262458310309546279142857693186363959188591583616304703028032473865618695352610619208807075506817751803992389184797625537124422405654702409468653669383797234726416128025527116187988339882807825612166757649692170685431884753094364621799505667509178224545333387613264064156175077410100878788515106974338686426101148305159563559892807185870666342068126815865923932095053293468620780410360269405963485338268714189858546068016391343620156044162031982804928558075181424761669958146532825703166075349238372583564979156251032621199470997570277295055862451099689834877624925191916529780640680837140972104147610284926164935815280088571593107266096002324282314781721492945813016043637540735654299016123659211516975536395219028028424150323077766687278015819928015152730812774346861361030439078475466652137996619977826735948977258798151776822454899895915815884399177065450865881904415615452715344093556017718827785633153674480677317027087207823118355634297973243008884688542015459347085236200952164925234164043707269015633897010959284714679360370503212101583866032239569137692983378592031647070956008231794098005000140368499828473512690272433314205422169099552781190425092365200579382089709905317336083906674885261674198290601322257415344972871334329280562030455941145157649417524096776961131191490575335443991501252528563648604326054684122484690255294153647054650709967324024341147170688600976836006713213811778527126848333572722548351460521684409273839156798115902761475796153722671776267132064435138631154522094843273383014883204217658344672529032918276770400137377017284817900738345705056884602852942913108758035461876629490795654373076557273787160616243612491440717568083813669529686532361005173536650948424392230338015953106627780893965875588406337006312943118314513459452010242571839109003048418235870901709787642053198259801391411011046395827509152872531189456492696425083089742214364977739697801514804087069944262152894125354498843730340054561657041568416739291571323463770214502741346080112762838145445543369368082698044913101437578035779387538915016806727375781656268096217909990209126478034324594364295707864)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3464723423825230713036875762894420732311302681184225440370336776069790,19797890041790804217986280237179553,37340209683300512244390,299849025319003227543577255,631635859755516942799583328910709858902696,383169560621908991149091840032848311675872798493057706,3050424501787622185336264336044,16771401888260292465008200579203912894803911348,37488252021223999972025,35420883269812655268539,290175846847588086878773948,5709682301697814919660655323112643766719750848,20528116218316737254034131379757762,461842574390338157274931907,696982703574168036743981461126198185697988,3050356800613450073411470664390,3050424501049698372592063324872,74445774203719413442108641271005520586,696981373372557189079511717144487114220236,279811905220486822755186775288039219918,305893801648711407458755281,30830500685095895032000235791360722,696982703249461283558143451036508325487326,3763488853161210035821708485343,696982698705854903084097495614643439477473,2525699946428766116524559082211,3050406367162404153156858847972,253901614928078610926510178516451566310,1285057764739137986846318266861391209177831,85080409377227021309897257387905950445,275661946304400851691807496,696965421338087841423958048743962008527626,83315585052693087100508814410671931422196505912093,3050406367162458202950262367007,36560979419969523221997833439201496509396778252844612469334818,51025775914042452559138317577734177183945019369548376422916901,299507543408369375204420862679199264913710950606963611335559160624,3723878398533872686337485447986,670533303162974558225883354728059327886014292601774901,168167463934809638702717988143934153547,18580935553586547284406300650971981,990972705939005495668910945663446170084174,1328619227943643248255921733129047050494801,3109815400085126236027799642963,544801046671373414751682749467292609700290477812818834,422945496532688975149869224473924335293839672967341190874619880406,3783299521305122741461758976986,23853123918256237796296015341593563,3050356800613450073412544406492,9220037974896929349874073808714305998452962096979770483677,2085401890600845362024164787086455087604708,422945496434477558045065840784245136219211361637936369364970152934,20528185551422598005790920004019177,2453565796807153894244435107311696775246369580382708724121152426025976,3060906907669143141901570818484275427548279500652214262462347432873061070902862847]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 276028056606038818738463517963125029623720888408124907360942627746771665473417773957959260429277826184541517657742004735908709448578910248985981587868799794033485078870660691838843584725028728164832972858215724863230650512506368337837068192519289733986555121989923107072515570268494364661605706778495196651387269573278570583447186049348067721944404721573854424752766249848026584619952532528523938236084566015887305369284605300826129292940521912984920029176931373126766602726411497717334720756033640025587530964113540819707433265792863354054031076620396427487210859636581922362037348717491361536708263854105177188144756102912093893059530681793586341939126306714648802848955739660057456197674974793402965657509665620054505525471189663714286077769921819404605650543336484128823549270458036192496757701747270497617723678985300259220444948549241230396578375561911163644969057625724580640247197415250062860815740819614091045581633606455237888963194684655976589474310453610690271018416380111966308466751038059137115247927787193069561009346566431831542441047678957712721811206894962978949066404661914536793058404109298663967854380587395514328647623399315261570504025819731704725844234668883621416591121747669129706506663466794603854180078524950329196209264172025435267837972879416587365164851472500293951324566468179847585475274916836598674609817414621663796115049634446644755729072758591210763330244077986506247808386312378864458165814254060718839721673629390423968093705451554423122460170808037909226604049718011452516484315179702170279190609012632503616092523165800197516931605940122863511745352051003481174333049554583040442360643221097440118574356088597596591811230040746461375373752155041643547591055591279390265211394164043809564052161988287161451448312969158844608602982132835431249154389041296365247000091110906185997013751101958651262899474035261109237446012260521717376583875865113219983908554546432801116370179226358346950691771533151917741594617575121663316174952761318198652996642951418959779886034876152008594206850293842260943665329304151877259741370888231932044491545917644124205180408116751154629842794790207723308757579748569153435402623260219617691118729633952706327101476384702746238595415995187514202855734147392228913597802606304743376694937607558565606568367724261411999715721757634038273377568294145610165102159156056719820672260035499024455342744741650925709720634753566182288736132908531158876584842475215039034952016628580365529909024482564634111418333455117467026242653146760482833734389918916122872103688026507147079851054213173719495971579123191644891594186101842767965352727541334953899887668809362372490042213836174343060337570496692321458436672609844177226219087074125255213644682560069667569762178828682941015665428192571269690122912025596848088503103373985811979743507302582481179735882883472637888863747729997869760201363797205760865499876797372485327361049489283200913042506606087955970652775087314511546967174426733602125620185862851432276548306389262345558903654222234523464879855901333223463862151629376040)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [990970050079479301606182272353051282122179,3892303515982011415768521123268,4040856328371111521696307946949,3922014084599715015305992021446,4011145767428262395098728965575,3852689442399733719911641064904,3892303523656865888708413040073,4050759841010540090955609023946,10225355049705130639999141825683183863172036679216069289420,516724991904694937382058462669360821477286353377984428500869850573,544799951392726189259426036734850123582314636325889486,33102695064989130917800818062861775,18243686604871395363286530539244170796186412496,66503900300158685298708976107765353436613080982993,990972708859989429932058085208844562212306,33183824674380810056619835095459283,120968835235348696459057832810140607958,14766703519937664771529863341516247,4463010184562090264530655634901733191157108229984586245593,8118162779814186455793959035149340271391745499,56377825827973983315420,5068976825388954632832290606091631637510087274325265191203207221749213,33102090922442304257551995165156830,1388477019642077752463976083285665977673183,8118130106725354925127406955185882530178082277,25962752079892577412450068075095526,696978715322273227601225777172449145660903,25962752079892577412450068075095528,271841891267060931991415077343540225514,51629088920224311284798076267607741842126793705794804634265067,117291216078104662915382775863175424173197870376430,411052931922660649335399919,75530551090355645234157523605246283167241669446233467077666288,305892768649057676887270898,4040782583748739252703300101620,7871441896376427155918584988802734598599873590081603446267,32210268956585868438139043085231613,232516193334612962072704425819161653053504635549978328239267157822359496041983]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 144029739693144642070847465767598895184130345084963397877698572339701762793842935948857987602908800910762127199083576799863106800659012867110477956630944203062041928188642644152434291623810565687006981567317452643722867796572566683904400584158848279943941272671900137089827815506063614392725147765917775524446448836024777208315111419457728727029632304932570736057040726298206028192373462887905216112800370539563233407271694026111966993168138180693292255027844209721987709617497256803630991626404042807284057756363533233996537260968995843617744593201180009788178312862086788238991962334037095225643387870525934064952261463057481899718057851055230495717840429264050940126777616189074096414582888001273899770383115904785784393469344247785714602633436245681264241974004678175755124088164199068938891065821993424482772986930033005306286875849029926991387034591550310384881285656719250661673801735684028747278769138662336182394542289057419653444542790781552562840259780095934035224246267013762047316190114030056260771606504862385314139059564609456429293366562378220503405072009237470346670720432636858530158807517563607802408600922230405746872299326260827571230302135924929806024923554997651943313327064277035613948341028319575749571967786167325327687213446596910908974999375044196464134121946839157169753269519884871608498960511101405708758291399811703562682038113873235087041237103858188070488951706690685828824241918483473756607433025389488201520623013924192069812285698774243798923757596429689098669739304725173964004904363616366965474222755328293577142835950863867765105401771200635294270385594380492890245333156921293676131472188521566591246891572310009647815275725732960683048190658311553593851892532017818561857185739517811981062584354947826730672457583454761245001750344719756472080199806931024625618091088793944837284858258041526942318496053258419335923272744337740130060862276483415303509490715826525411327608924665918715570260924577152175632842636077993447504268760900548310760387681479608146580605609895361136221221402585763307927436116875772509111409866804280333046246190051648559734570760249239238460803170517526931690450509987595610145203912310092224140354217509061561121478846844482855568398121298883750117426418025546030542398303742456395146688242444947408444307052602068529613921135550631857089378053519972073250762920078110750182110018049900506906290385367575610445714619154870486407936966389759731009822134177484466976406422075670238828799846331926984669888757748709939935815372231719916762824962861846922457919244597234410290238183156382832487044944096740092437294883539367275037875539605948190816304407927128593496250875455556041641984207829943915812792038957140285178414075829504643651451194520299841723205976373863249628492663036998941025299785514510358151152770709525631092776056723998571662956098033256009177182091403727227465347228721879368783637682440643217036609678623583662879544876691992671185468129183348994090968488143920962339629)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [25962752079892577376412467714369126,302264663042668083249227386,3464761270430049100775845327185602936022969972660723715118941363676865,33102695064990606729426090306774763,30830530399284500387288126004832016,544817855323077626094325449758214949038474672757942033,6228606679126981956307602545483886168360465111877856175907,422942885160155637185868085097843791601964513268328930257341949743,3464748106393590531127508087432137160306946971110307031251793453426480,275662536672268804435388209,1742410557024507142323200684293405552191285,8118130108718953460535878606040766833167050573,696982703574217560394166525177855936833364,36560979437936129340387350537876065117849158392203407818434396,544801048009635945266296415530800919416001577184339832,4463010184564053035027050038801650519487418717400404797371,51629088827436495333933711796692199182635417353878959345805271,51629088935190088051066522150013474529141531827071553874339800,51629088899272223812022252032239716080306160336007355698161625,51629088917231155931544387091126595304723846081539454786250714,3050351964467305641938741143515,160191284693422927431239331928595703772,25962742176372263129407868882102237,10304702149267915897954249730959327,85080895838117053451504992686529914848,10142165521884764038231549381879777,84416120105873029470470410794578520034,71786750255154611560057517348058441700,691530873975395427511445314663221188765669,544801047920367615633296610901182281181948448638674918,85080409446527484403136395643775133671,153831165480974957618437477632139277561242736338921,66503721807064205816181177923464201555249195067371,921958352523986892022941902876907279334650404248168428,10304702135969731882193328809093110,302264220266747311642552312,422942080612226714636548915617279067312963598596638211690478872571,682505924576011104970480929936532098046963526179006463]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 7458338203453230969624676253162377745248167181800878226760795306396850931910366221248591572051821804466600011715415096958013254405975133512241209133735000192982604752796836036513755344129928435945326994606304210986587058666824103993082282871859836468490195538818882199175421331373439070539515823909733152760844606957326601765442283578617042514053676299304898823742707067201575964572468881002480630958813672338040473178610843132909933825193172410672355378027386027125784916527211294438682530378435122516623982137178364300111372488656086731220789548049734825514672120598225452726432713850921802842070590482087965897335971445520095596363714218680452230164023186158947791478790299556612801510665851942807614560998566550604105712915319079313676922272022828424843572507988997481942558777846829967675156628189400043492743081693097155884198882287037208536354330276177331709021349126853764565236062062274403752075183499190588619619943156074808543375464825794368130077815523008698693706589743256605320457820962928446830000014115396717775982830751465066236480408861943773805985979217831682066660217154457589192607011754554820371160393753703855429996783256970060770718025205337303056385685904395971381238942024535514008571402113442809200403446669252060190435456603536469985865226716496368511082045287168227202240082620724167517823697124717384417214785850403128357509439570650669869826911143097377526604004095349881864025728368549064119956650542054871844729165449204073817763923662886832804578948204033259889593121471409014214128544501803808570773639987305786721774387069934660244749958259997436784045856482873504977005435825307704913784303436974098612246318552386419781270900272887955390840762973118143038325169748834158929119181344380641417854765280495262645549711730177351984416116787031393627771068081734985828579701476196848563170712359366802591243170166699962676374742175434731400772309934211001022583661400286078255024956127715897896507200530083036351308957850559774815674474906706603169310812486087922981864851748167851837318064122590032917584723223741700413891271704351386647366965546869225135684217178667442662905678544163510603225959806090801046471946905149273056636755603634578028088699329074410504991599513879472037990800385870950832480394301326004756311828780237085388579880484023618233257786489668112432961466472786569513460792361743467833728456788538853683019882050906434212260042236544986840935182497508065125527423912921201234484638629728335611627395845756357780453054403986504767993119911748547385904465038292224100441833298150293943319261188724037576386706663284102384893306632688726379227670778135192077371077287454914136763437533518733119366578668869854600389038024445415758831693991437611853790951908445725592442910375303551448324577244437816938128118767994294082647777176340408629965024113378459274327727499375163983253213436439253128195696207057607318185017297366585697304879649118152556153566009468024775308702961327635706584775131921269743182236859879912060209444079806051725355241394154334490355022877240790353585254690760534360150651662098475849891132259463897224806927632)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [204719610710948815764417724282999973894,51627593042941652195133350532383084232101911666866641079019917,51627593054915004671253430715742798889672528522819695180425677,11463971552268349232446811623138513156214303190,80427868191265308566957683848541907422,51629064268593168044079589787775742410906488257909090526603743,1047162329672177985226341332738082651831534910961833639592479941521464340405926063753762089471]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 43383133634682502968381027862570820426705951818659956988904471094415412378572106269774256867360918095163967221256141224305512670911412396140463287162737995902067599055844436830856645903493975848917243045926350982269373532581019613987803727639306224482345329919661364540990919670954594317352661138844557622659585061854708574131757833291003748900707272199709325563753589380399582596623963891732878534693676486192001726691982455154201128220643205048724245219213549081965152801612336643016330281428785776824769388659861311884303570117303375524217973775570336445182731282694059934439338171914565665886136248685678619470814902960640748682515584249863349234768417075281232799103651596941852283583539080923182258366577081524750496846505462494530895064547360046751720070711195575257342693807551244049820149226981565425354836697639783914169484263220489030008496176473550919026405539677183796772407038411072103854933543181518822018210175386291337214371046983875624450808631210469347483279764792395267153828887707946006201564177539846063156299235486292592473159616877824596597516024575555341485594795601176829005911335080452506154626238439189084851604168155888181172464234418943997925872414951616952786698637691318848649822829763196691195629135129707003454022283619069650749527368039655348491414380017660092942325956220164265469059180415403828454700869713586903849745391952261092364835216068781557974632381703773884891740523997023966388009181673157078881609239893060981420259826226995477269078063857134204142332239218012961720006574090949127891845798972864734937539018385813077440147834775056028634021173202326592855619909791102069779661720544669969644862523237257906358872424948136987039630678969663357120902178285931861746494941060310286374011642546549469268494894061858857399573409232098269119925932162739305829527155677825398747605979219670452454825966428179621912650815031726739338672451214627631329905726641365634716119822192477788901139249552885280449345818112014724090911927550888920286031570369112044846825104554989613472949155301466651215431910231772081989208561401242213615484009662637600557718735278904299275084225616058799088973535547174641746449158693691423238831326118753272890876481449098815460271929818602953066427420195242586577186599722682337495273422374577375841233050467105034411514140199302033937066338466928264070642021130715402659726304319032392006364212324072346074536437206776827974882111505343763005371042626620955612904568986914305243897827863400521248262820565701752220485658136381369341643469435565403457298118312890196735090548165542606385185200947270353251739305739702619592786575928248539834050151093444644435434273842417192775085617594314485043409590687146420658812060341670792996755897958569497832822078960369053992403388893186718346417660541401306458678616136364168624236290018480369487866900104442851567352753307726931781591922742570048353839237221123434575949789532717072892)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [20099611007445009568470124552790455917422356849100927335077872413137054437,51627593042941651570696149421203629522790554861346320632687375,3723878398533872699523302992656,90623807091904250752345112718809120134174161677097,33832327020622881016240913838123867,422939670205160326150377170385226441426703167279547280604785454005,34156647478486546852604745595628470,51629088899272223812022240726418925094977239686576802148297655,6302196416374713326500987662955122881800346920797713902520,51629088920224311284798064961786950856797873056364251084401594,51629088935190088051066510844192683543812611177641000324475835,475134706540772877901376448,494477519654606944696675265,2227012525008715254307437809966329442905026,3931917597239485893327519919044,473925781585963740888247247,470299004127119853364128720,493268594771864198888238033,478761484936488648791763922,990985338392238099850286400444697523432406,14766644073426270429672445659196375,120969565312942190842306503468735179737,120969565342649120432670026932460596189,120968835235348696458985766420009659358,544812374691937641190557511092287359950968280527154143,544800682545001847024278163593011487765565494214044641,544801048009635944597139128174145623968925660990122979,117293624564035938356561177470644715352647137373157,137394892159134502058230790843221751469748316318695,30830530399284500837718460707810281,120968023790391191577770456614251015146,120968835215541655535343843232401730544,6302196416374713326500994802393021181981268903971865406449,14318069404789543365324659080500817084430461938,6302196416374713326500994802393021181981268903971865406451,270826244899466171747707893,270826244899602522196093942,37189807122656219540471,6302196416374713326500994802393021181981268903971865406456,3723878399419406489252932529145,8118337015022713826557269467023700085234674682,990982678637736515760749906124101401881595,18199477119762001237582962873585270666141019134,2270617845029547962438973030073222111865855]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 89937679028147762759239572315859603757069795041426397079443496261847781178900071435778826272228609281396860268285506945768942090729306658481412462957352952218633487629227953472650537542778424306702829041105960186262671580919557994130423605797893246713108268328016583590665797015933622294967482387043444525865621764873759286989416029658999686738777877517209692946724733906496777857287458049948688844143718230211167578564804959260880137834714787309118464535793342832025034042623503621310452399882556293297697253722887072155619259430644314872404194063607669584812325782188682522985496410429476360950256201785615693785215331348628909028170617960328143042630376681383811848011448574592173776222288577336108007123692106026770142701432506445327119286370916514535733573568676232397984755325980247394898720860288374152341500132914422340447211388109370673055140879151978298543213733780890808541466168206116982607672678357708791913995075273367761114645693826064862062130247302988054572224265010768568170967267199822334747107571290528253070809987926849349631713988129125144244737759780476566539099831148152146756392040974895818764184767351989926249374549981008022108472102273639319782295192587965663883773953189673836909190690309169146121371474410002345116926640984636414784781800825837824857159704443351699928039741655833895896566954976977592523318447040529898494151332013306673070648988330632365038970715220613351140885209492268545872390252797469686096535747565913283677319864194580673504455314530457086506679175509886720350227576472167325128140806204486537918067563774156683878959679454011869986754692503760644811351980582555865027539631029445133625696787102291301462113920241625708569942037439929278304298720222316118958047232417183924584675616698422878299781677661581119725691509892713127606024256722900123549055780757386237749993868935201076448467924052604010403438920987267157707838892038201352750995398715027928327174882388885583326696296604327779271381073231529462699005805358266987387621292812263825577906629623137632140388809159558299558277548588723779210600480565611218714530825329271630803697755865795760434216226689963681435015314601392284423002333019560182583518894885840014123817034683501786257131002793793345217079059373585687152759289832961716967699984057778698509458189470789963043808646322446284429937287825185497721616564335385692647225037615073349506543574514526122340718749184855860905046556925503395001828047043525680109510049199242022388930873176553397841513658087387229845816137923400428994459355764445633390992125273588783485345301395535958470958323219482161808086347536325287228700414115326349916798319362807849143932658169342116318010461656847844451608988214860576775576181300607768771988193562777070971292884810028404018655204806998491217882684120018002475573229899461234598016088236298978224952674830891662417531254971444842352739196360372501491415885306925101467089068126247316552171185535099185120006038634120591127606565087767384536646860310531662459676565636067203969089214941834721759155151910600165223472026179345786958311721496546713427322640301)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [270826244305052593585826851,304676167326363787934247989,310731571484855546544860267,310730685608794444258815119,11329769538215038920368252170834801084473846929,310731276336950367192034451,6302384988815811719564033903444572133668664028629700619437,85080734054212825658410551998684343477,769331547452189812467992835766396410549923273126096329,6302196416374713310138191034842808486354482008746672172505,6302295194155214108886738244227959127429613587002672721403,3763492480380958378719895531004,3763492480381246622294750408190,120968348249508007360218983602808598015]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 106589175197194910523913769132866898215649165280008854369417675407125008581317763199374121068445197443175548757313289442182950893612867043580843313209057212265467328263847712652126462926853607342281707235996450749189273932888958516077592740183777566851407106759013203421344467139283886020795920227847671091526040460886721422520502817524597682956430993587224432827503414614170680217762683324919462313750550354661190954637161311497255080700270510486693390329107692081539478860009252905716712331835163968701679666572290691405459538217953185079837206044156297283402368735871578250392811483508765860539565968914428294716099344221727176978248308261213981637858254143163198065039873214205996972700355469287504126229659904529458651734939617579357273447694065441996195247353776304400804840020716632894519009615928609561797481627093115241711206850339022934231449859392893688147144651917822616321405480733706029487593829601435571813700896959979924595423273644007598640861215696377871854343575564822876174613460268498635086824649360345013576056081838722579610711946214583039940955027709594536114452045253161230101962885533904169053737942882889793194391705450005418387614181265340267417234462199778720338040814142041111007919564088810446043717318436323021856131161896997055247039657066674369457495749966952395479405421705635668988189380347962124883111334915146440853877780772293311631417138451782738972654328068634254908828350555380369291065362716451869555766457055246867331892982479447479829683798241374744847486902760082323694478381565088824897854076563078964410896086022088945135351729887185651125807292022540995318483557287998679525418920257638335058818837783745996498498277121665283428033906080504604689642951384484915420346519954649386292637275401585658402091524662394943548513452101645848800202317816273188847348004300092894612435917027155163761109998134975483298399630812044563732031660935116758237016339086408885076731274894262747332944507943514080646776016085917045606852156011620765032247791770444114429428047278077529746435522459070169458596818624319866993545871696897908797022253124633709051276857055784336612426588292918846297136373941928205245305116442533988205716287499777031109131394304766376690867890961609072653960403268934073073401532611643230620414358286802039603637424697062020035821560842694749001461093745835692771516764100247533241519184400920925499078204776697419511099583960116692906502498586345417636564612795445773687365382369288682537683019651215234103601511601719064775534465253969014751413193792250105264764166383009312094402082593388010120215095893045217290730746319090767721272962508161125524087910791314731293523092685081031724206557049168191398515707583555935929860730101195445866378147190465030808049784618179323240115456317461838689335741233395912609765506402306541314175814206890894663655185160617738785114314494799465322824211516689109208699041340318285368483364179864968649963724382521604743286174229763173849748653167953680248644298898968652325673459870508199296247341771298326324)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [93910044675688643904133944712482753092588034502233]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 90 s15 11776 (Replay.Compact.unpack 90 11776 20847353207828214607368640262688535301435034954087327679591333438147597129651592955118248840305532392161244369277509883191105556725509962445352484142377842322350429452694002396246040315629932174440717267742121644429976456418197383424123875686991635038907016872792553015378791518987792194400944393166381853629750043864267993667046430752468147621214011438949695348767267537281881163675102930231713573946148845779317096284211747516498694622356200172502989396462810341501032067769290508786876191582839651235004647214729)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178474632390853426734230558169767000731922012276343021989100186916356096 := by
  have h := step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))) 11865
  rw [show get s16 11865 = 231584178474632390853426734230558169767000731922012276343021989100186916356096 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have bit10 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 27 = false := by
    have eq : assign z 27 = true ↔ Seen z 26 0 := cell (x:=26) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178474632390853426734230558169767000731922012276343021989100186916356096 : Nat).testBit i → i=29 ∨ i=41 ∨ i=53 ∨ i=54 ∨ i=56 ∨ i=62 ∨ i=65 ∨ i=156 ∨ i=180 ∨ i=182 ∨ i=192 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178474632390853426734230558169767000731922012276343021989100186916356096 : Nat) < 2^k := lt_of_lt_of_le (show (231584178474632390853426734230558169767000731922012276343021989100186916356096 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178474632390853426734230558169767000731922012276343021989100186916356096 : Nat).testBit i.val → i.val=29 ∨ i.val=41 ∨ i.val=53 ∨ i.val=54 ∨ i.val=56 ∨ i.val=62 ∨ i.val=65 ∨ i.val=156 ∨ i.val=180 ∨ i.val=182 ∨ i.val=192 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
