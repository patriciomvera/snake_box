import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))))) (.fork (.fork (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (leaf 11545744547843))) (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (leaf 77524764762243)))) (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (leaf 90719172731011))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 7231862348606289805445) (leaf 1105927)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39033266823171) (leaf 39033669476355)) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (.fork (leaf 1122313) (leaf 22541666164741)) (.fork (leaf 22541666230281) (leaf 40134926082057))) (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 110510650499205) (leaf 92919001325701))))) (.fork (.fork (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 92919001391241) (leaf 110511187435657))) (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932)))) (.fork (.fork (.fork (leaf 41232558546947) (leaf 41232692764675)) (.fork (leaf 41233498071043) (leaf 41234571812867))) (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (.fork (leaf 1155085) (leaf 24740957888517)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 81000833945388945089052676) (leaf 86321394720901)) (.fork (leaf 112710479126669) (leaf 112710479093893))) (.fork (.fork (leaf 25840603766799) (leaf 81605370723237347941498886)) (.fork (leaf 96217938927759) (leaf 7600770206283894702214)))) (.fork (.fork (.fork (leaf 7600842271574514024582) (leaf 1187857)) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072136))) (.fork (.fork (leaf 97316511015053) (leaf 97317584773263)) (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080))))) (.fork (.fork (.fork (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)) (.fork (leaf 7674638256168252850312) (leaf 1204243))) (.fork (.fork (leaf 82814444134824463330082835) (leaf 83023128322179)) (.fork (leaf 116008477155459) (leaf 85222285795459)))) (.fork (.fork (.fork (leaf 116008611373187) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (leaf 46730922074131))) (.fork (.fork (leaf 46731190542357) (leaf 86321931657363)) (.fork (leaf 99516071190675) (.fork (leaf 117108257235091) (leaf 99516339626131)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 117108525670547) (leaf 117110136283283)) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (.fork (leaf 99516339626117) (leaf 117110136348821)) (.fork (leaf 117110136283269) (leaf 7822230218758660702340))) (.fork (.fork (leaf 1237015) (leaf 17044108140563)) (.fork (leaf 47830836387863) (leaf 84023517546404981246148614))))) (.fork (.fork (.fork (.fork (leaf 87421443301523) (leaf 100615582834835)) (.fork (leaf 118207768879251) (leaf 100615985504407))) (.fork (.fork (leaf 118208171548823) (leaf 118209782161559)) (.fork (leaf 100615985488019) (leaf 118209782145171)))) (.fork (.fork (.fork (leaf 118209782210711) (leaf 7895918115861830975622)) (.fork (leaf 1253401) (leaf 31338296188949))) (.fork (.fork (leaf 48932092911641) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 84122774184073)) (.fork (leaf 6789122479188201341064) (leaf 7969822190145161576596))) (.fork (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (leaf 1269787)))) (.fork (.fork (.fork (leaf 32437673631771) (leaf 32437673615379)) (.fork (leaf 50031738740763) (leaf 85232590831888008332066826))) (.fork (.fork (leaf 87421711769747) (leaf 120407194837147)) (.fork (leaf 120407060603027) (leaf 120407194820755))))) (.fork (.fork (.fork (.fork (leaf 8043618172539877081226) (leaf 1286173)) (.fork (leaf 103914386186389) (leaf 121508719730843))) (.fork (.fork (leaf 103914654638229) (leaf 121508719763613)) (.fork (leaf 103914386137229) (leaf 8117288054694580748428)))) (.fork (.fork (.fork (leaf 1302559) (leaf 18144022454287)) (.fork (leaf 17044242358287) (leaf 52228882915343))) (.fork (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550765582)) (.fork (leaf 122606352326811) (.fork (leaf 105014166282391) (leaf 122606352326807)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 122606218076303) (leaf 7010483411371519295630))) (.fork (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104910)) (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)))) (.fork (.fork (.fork (leaf 1318945) (leaf 35736342749213)) (.fork (leaf 18144022437905) (leaf 35736342749209))) (.fork (.fork (leaf 53328528793625) (leaf 35736342749201)) (.fork (leaf 53330676293663) (leaf 35736342732825))))) (.fork (.fork (.fork (.fork (leaf 35736342700049) (leaf 53328528744465)) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (.fork (leaf 88521357631641) (leaf 123705863954589)) (.fork (leaf 88521357598865) (leaf 123705863954577)))) (.fork (.fork (.fork (leaf 88521223381137) (leaf 123705863938201)) (.fork (leaf 123705863938193) (leaf 123705863905425))) (.fork (.fork (leaf 1335331) (leaf 21442960056323)) (.fork (leaf 91820295217283) (.fork (leaf 94019452690563) (leaf 124805778268291)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 24741763391523) (leaf 55528088969251))) (.fork (.fork (leaf 55528357404707) (leaf 24741763391493)) (.fork (leaf 55528357437477) (leaf 55528088969221)))) (.fork (.fork (.fork (leaf 55528357404677) (leaf 88255274414891845003001860)) (.fork (leaf 99517145063587) (leaf 125905424130211))) (.fork (.fork (leaf 125906229436579) (leaf 99517413531813)) (.fork (leaf 99517145063557) (leaf 125906229469349))))) (.fork (.fork (.fork (.fork (leaf 125906229436549) (leaf 6641602578041397330052)) (.fork (leaf 8412526040113757855906) (leaf 8412490009117514285188))) (.fork (.fork (leaf 8412526040113556504708) (leaf 8412526040113757855876)) (.fork (leaf 1368103) (leaf 25841275035683)))) (.fork (.fork (.fork (leaf 56628003282983) (leaf 88859811120682653817520134)) (.fork (leaf 88859811120685952352403462) (leaf 96218610196643))) (.fork (.fork (leaf 100616656707747) (leaf 100617059377319)) (.fork (leaf 127005338443943) (.fork (leaf 127005875314855) (leaf 100617059360931)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 127005875298467) (leaf 127005875364007)) (.fork (leaf 8486285992611741450374) (leaf 1384489))) (.fork (.fork (leaf 57727112241189) (leaf 57728185999399)) (.fork (leaf 26940786647049) (leaf 89462576903014139050622984)))) (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (.fork (leaf 101716168335525) (leaf 92919941079177)) (.fork (leaf 128104447402149) (.fork (leaf 128104447385737) (leaf 6789194545579406164104)))))) (.fork (.fork (.fork (.fork (leaf 8560118009301034123428) (leaf 8560118005452542083208)) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016))) (.fork (.fork (leaf 1400875) (leaf 32438747504683)) (.fork (leaf 32438613270563) (leaf 58827831877675)))) (.fork (.fork (.fork (leaf 32438747488291) (leaf 6862972516324592599178)) (.fork (leaf 8633913991695816810634) (leaf 8633913990596238000266))) (.fork (.fork (leaf 1417261) (leaf 59926403964965)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 1433647) (leaf 91276186993368266130636814))) (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)))) (.fork (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)) (.fork (leaf 8781505959233624260750) (leaf 1450033))) (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 26941189365777) (leaf 62125695688749))))) (.fork (.fork (.fork (.fork (leaf 35737416622121) (leaf 62125695688745)) (.fork (leaf 35737416622097) (leaf 62126769446959))) (.fork (.fork (leaf 62125695688721) (leaf 35737416605737)) (.fork (leaf 62125695672361) (leaf 35737416605713)))) (.fork (.fork (.fork (leaf 62126769446957) (leaf 62126769446953)) (.fork (leaf 62126769446929) (leaf 97318524493969))) (.fork (.fork (leaf 132503030849705) (leaf 132503030849681)) (.fork (leaf 132503030800529) (.fork (leaf 7084346957107568115856) (leaf 8855301943827497320616)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8855301943827497320592) (leaf 1466419)) (.fork (leaf 63225878437923) (leaf 63225878437907))) (.fork (.fork (leaf 133602945179827) (leaf 133602810945699)) (.fork (leaf 133602810945683) (leaf 133602945163427)))) (.fork (.fork (.fork (leaf 133602945163411) (leaf 103916265447589)) (.fork (leaf 101716973625493) (leaf 103915996881045))) (.fork (.fork (leaf 134702859460773) (leaf 9002839869819446395028)) (.fork (leaf 1499191) (leaf 93696104730989123407855654))))) (.fork (.fork (.fork (.fork (leaf 101717107859607) (leaf 7010591510958326464662)) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142))) (.fork (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)) (.fork (leaf 9076653868811560468630) (leaf 1515577)))) (.fork (.fork (.fork (leaf 35737953558569) (leaf 35737953443865)) (.fork (leaf 94300641405253634983526424) (leaf 101717107974313))) (.fork (.fork (leaf 101717107974297) (leaf 136901614297269)) (.fork (leaf 101717107875993) (.fork (leaf 136901614297257) (leaf 136901614297241)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136901614280857) (leaf 136901614182553))) (.fork (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770)) (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)))) (.fork (.fork (.fork (leaf 94905178115550791936065562) (leaf 103915996946589)) (.fork (leaf 139100905971869) (leaf 9298023808194401697964))) (.fork (.fork (leaf 1564735) (leaf 35738356244527)) (.fork (leaf 35738356244511) (leaf 35738356146207))))) (.fork (.fork (.fork (.fork (leaf 34638576082975) (leaf 105015642808479)) (.fork (leaf 140200551833775) (leaf 140200551833759))) (.fork (.fork (leaf 140200551768223) (leaf 9371810785588751483038)) (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)))) (.fork (.fork (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)) (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928))) (.fork (.fork (leaf 1613893) (leaf 55531042054213)) (.fork (leaf 55531042086981) (.fork (leaf 55531042021381) (leaf 97926681079912863791333380)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (leaf 125908377215173))) (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 125907840311429) (leaf 125908377182341)))) (.fork (.fork (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)) (.fork (leaf 8412670170696942895236) (leaf 70))) (.fork (.fork (leaf 198) (leaf 4899528711)) (.fork (leaf 6912925767) (leaf 5839052807))))) (.fork (.fork (.fork (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)) (.fork (leaf 13893181639) (leaf 14430052551))) (.fork (.fork (leaf 15503794375) (leaf 14430101703)) (.fork (leaf 15503843527) (leaf 15503909063)))) (.fork (.fork (.fork (leaf 14430036103) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (leaf 1646665))) (.fork (.fork (leaf 57729796874311) (leaf 114912455614661)) (.fork (leaf 119310502125765) (.fork (leaf 128106595147973) (leaf 110514274869385)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 128107132035271) (leaf 114912455614601)) (.fork (leaf 128107668906183) (leaf 119310502125705))) (.fork (.fork (leaf 128106595147913) (leaf 8560262142083443753096)) (.fork (leaf 74) (leaf 202)))) (.fork (.fork (.fork (leaf 817072465783336024931681452042) (leaf 13893214411)) (.fork (leaf 14698520779) (leaf 15772262603))) (.fork (.fork (leaf 13758980235) (leaf 15772278987)) (.fork (leaf 15772377291) (leaf 14698504331))))) (.fork (.fork (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 1679437) (leaf 51132727140427))) (.fork (.fork (leaf 59928820162635) (leaf 44535388921869)) (.fork (leaf 51132458688581) (leaf 59929625469003)))) (.fork (.fork (.fork (leaf 51132458688525) (leaf 114912724082885)) (.fork (leaf 121509793849541) (leaf 130305886871749))) (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 130305886871693) (.fork (leaf 8707854109071898083468) (leaf 1695823)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (leaf 43435743043599))) (.fork (.fork (leaf 114912858300615) (leaf 122609439695047)) (.fork (leaf 131405532717255) (leaf 113813078204559)))) (.fork (.fork (.fork (leaf 1712209) (leaf 62128917192781)) (.fork (leaf 62128917192777) (leaf 62128917192721))) (.fork (.fork (leaf 101553901350691461298487368) (leaf 101553310987325458780586000)) (.fork (leaf 123709085556937) (leaf 132506252353741))))) (.fork (.fork (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132506252353681) (leaf 8855446076609906966728))) (.fork (.fork (leaf 8855378520966094717072) (leaf 63227757764691)) (.fork (leaf 63227623530515) (leaf 133605092925651)))) (.fork (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605361377491) (leaf 133605092909203))) (.fork (.fork (leaf 133605361344659) (leaf 8043744303020015894674)) (.fork (leaf 1744981) (.fork (leaf 102762974726248130400632900) (leaf 102762974726248130400632852)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 121510599237829)) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540))) (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)))) (.fork (.fork (.fork (leaf 1761367) (leaf 52232775721031)) (.fork (leaf 103367511432038939215151126) (leaf 119311441748167))) (.fork (.fork (leaf 122610110881991) (leaf 135804250415303)) (.fork (leaf 119311441649815) (leaf 118211661586583))))) (.fork (.fork (.fork (.fork (leaf 122609976533143) (leaf 135804116066455)) (.fork (leaf 9076798002144061571222) (leaf 1777753))) (.fork (.fork (leaf 48934106603545) (leaf 53332287348761)) (.fork (leaf 53332287332377) (leaf 123709622509781)))) (.fork (.fork (.fork (leaf 136903762043093) (leaf 136904298930391)) (.fork (leaf 123709622509721) (leaf 136903762043033))) (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (.fork (leaf 136903762026697) (leaf 119311307448473)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136903762026649) (leaf 136904298930377)) (.fork (leaf 123709622395033) (leaf 136904298930329))) (.fork (.fork (leaf 136903761928345) (leaf 9150593986187843240136)) (.fork (leaf 8265118743802991411352) (leaf 9150562459341049888920)))) (.fork (.fork (.fork (leaf 9150593986187843141784) (leaf 9150593986187708924056)) (.fork (leaf 1794139) (leaf 52233044189259))) (.fork (.fork (leaf 51133398212635) (leaf 104576584825608357357961242)) (.fork (leaf 122610379350219) (.fork (leaf 122610245066955) (leaf 122610245001371)))))) (.fork (.fork (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 68725987057755) (leaf 68725718605909))) (.fork (.fork (leaf 68725987057749) (leaf 68725987057693)) (.fork (leaf 68725718556749) (leaf 68725718556701)))) (.fork (.fork (.fork (leaf 105180088500219139439820828) (leaf 139103322218715)) (.fork (leaf 123709890977949) (leaf 139103053766869))) (.fork (.fork (leaf 121510733455517) (leaf 139103053766813)) (.fork (leaf 123709890928845) (.fork (leaf 123709890928797) (leaf 139103322218701)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 139103053717709) (leaf 121510330736797))) (.fork (.fork (leaf 139103053717661) (leaf 139103053652125)) (.fork (leaf 9298167940976811344076) (leaf 1826911)))) (.fork (.fork (.fork (leaf 53332690034719) (leaf 53332690001951)) (.fork (leaf 123710025195735) (leaf 140202833862875))) (.fork (.fork (leaf 123710025195679) (leaf 140202833862871)) (.fork (leaf 123710025162911) (leaf 140202833862815))))) (.fork (.fork (.fork (.fork (leaf 140202699612375) (leaf 140202699612319)) (.fork (leaf 140202699579551) (leaf 9371954918371161194702))) (.fork (.fork (leaf 8265145767599913156766) (leaf 9371950412022486253726)) (.fork (leaf 1843297) (leaf 53332690051153)))) (.fork (.fork (.fork (leaf 53332555800657) (leaf 106389051217826615441096736)) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))) (.fork (.fork (leaf 106390194929469984315408416) (leaf 123710025113761)) (.fork (leaf 9445746397716005191888) (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848)) (.fork (leaf 9445746396616225063072) (leaf 1859683))) (.fork (.fork (leaf 63229100073059) (leaf 63228697403427)) (.fork (leaf 133606166798563) (leaf 133606435234019)))) (.fork (.fork (.fork (leaf 133606032564387) (leaf 133606166782115)) (.fork (leaf 8634112179769926238370) (leaf 1876069))) (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)) (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852))))) (.fork (.fork (.fork (.fork (leaf 130307766132901) (leaf 128108474179749)) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))) (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)))) (.fork (.fork (.fork (leaf 1892455) (leaf 61029942616135)) (.fork (leaf 57731273252903) (leaf 61029808136231))) (.fork (.fork (leaf 131407277777095) (leaf 128108608413863)) (.fork (leaf 131407143526599) (.fork (leaf 127008828350631) (leaf 135805189808295)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 57731273498665) (leaf 62129454243881))) (.fork (.fork (leaf 62129454227497) (leaf 62129453998121)) (.fork (leaf 108807751488355205487591464) (leaf 132506789404901)))) (.fork (.fork (.fork (leaf 136904835916005) (leaf 128108608659625)) (.fork (leaf 136905372803303) (leaf 132506789404841))) (.fork (.fork (leaf 136904835915945) (leaf 136905372803301)) (.fork (leaf 132506789388489) (leaf 132506789388457))))) (.fork (.fork (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (leaf 136905372803273))) (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (leaf 9150666052579048063144)))) (.fork (.fork (.fork (leaf 8855486620552901755048) (leaf 9150634525732254580904)) (.fork (leaf 9150666052578913616040) (leaf 1925227))) (.fork (.fork (leaf 61030211084363) (leaf 109412288176133265261609002)) (.fork (leaf 130307900334283) (.fork (leaf 138004616011979) (leaf 130307900137643)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131407411765419) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (leaf 62129722712109))) (.fork (.fork (leaf 59930565189677) (leaf 68726792478765)) (.fork (leaf 68727060930661) (leaf 62129722662989)))) (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930605)) (.fork (leaf 62129722466349) (leaf 68726792429613))) (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 132507057873125) (leaf 139104396091627))))) (.fork (.fork (.fork (.fork (leaf 139104127639781) (leaf 139104396091621)) (.fork (leaf 132507057823949) (leaf 139104396091597))) (.fork (.fork (leaf 139104127590605) (leaf 9298240007368016167084)) (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476)))) (.fork (.fork (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292)) (.fork (leaf 1957999) (leaf 62129856929895))) (.fork (.fork (leaf 62129856929839) (leaf 61030076833839)) (.fork (leaf 110621361578709332567834702) (.fork (leaf 110621361574202983892762670) (leaf 132507192090855)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140203907735787) (leaf 140203907735783)) (.fork (leaf 132507192058031) (leaf 140203907735727))) (.fork (.fork (leaf 140203773485231) (leaf 140203773452463)) (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462)))) (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946257)) (.fork (leaf 62129856913489) (leaf 111225898279995991999184944))) (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (leaf 132507192107241))))) (.fork (.fork (.fork (.fork (leaf 132507192107185) (leaf 132507192074449)) (.fork (leaf 132507057856721) (leaf 132507057856689))) (.fork (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896)) (.fork (leaf 8892402629997261095088) (leaf 9445818464107209818288)))) (.fork (.fork (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056)) (.fork (leaf 114) (leaf 242))) (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679267) (.fork (leaf 7852679251) (leaf 7852679219)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7986896995) (leaf 7986896947)) (.fork (leaf 8255332451) (leaf 8255332403))) (.fork (.fork (leaf 7718330451) (leaf 7718330419)) (.fork (leaf 7718199347) (leaf 16577896691)))) (.fork (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (leaf 16443662515))) (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (leaf 16577880243))))) (.fork (.fork (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (leaf 16309313747))) (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (leaf 2007157)))) (.fork (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 64329148571733) (leaf 139104933028083))) (.fork (.fork (leaf 136905641320677) (leaf 136905641320661)) (.fork (leaf 136905641320629) (.fork (leaf 139104664576229) (leaf 139104664576213)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 140204444672243))) (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 136905775538359) (leaf 140204310421735)))) (.fork (.fork (.fork (leaf 140204310421719) (leaf 140204310421687)) (.fork (leaf 135805995376823) (leaf 135805995245751))) (.fork (.fork (leaf 136905775456473) (leaf 136905775325369)) (.fork (leaf 136905641238745) (leaf 136904835801273))))) (.fork (.fork (.fork (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888)) (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560))) (.fork (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672)) (.fork (leaf 2056315) (leaf 68727732068411)))) (.fork (.fork (.fork (leaf 67627683504187) (leaf 67627683373115)) (.fork (leaf 140204713140467) (leaf 139105067229419))) (.fork (.fork (leaf 139105067229403) (leaf 140204578857195)) (.fork (leaf 140204578857179) (.fork (leaf 9372081034554964132026) (leaf 2072701)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))) (.fork (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)) (.fork (leaf 9445872513900345131228) (leaf 140204578824383)))) (.fork (.fork (.fork (leaf 140203773386943) (leaf 9445881521099734106334)) (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230))) (.fork (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766)) (.fork (leaf 9408965512754617893054) (.fork (leaf 70926889525345) (leaf 70926889525313)))))) (.fork (.fork (.fork (.fork (leaf 70926889394241) (leaf 70926084087873)) (.fork (leaf 3162371) (leaf 3187075))) (.fork (.fork (leaf 3195139) (leaf 3219847)) (.fork (leaf 3227907) (leaf 3252619)))) (.fork (.fork (.fork (leaf 3293443) (leaf 3326211)) (.fork (leaf 3350935) (leaf 3416479))) (.fork (.fork (leaf 3482023) (leaf 3547567)) (.fork (leaf 3178765) (.fork (leaf 3195149) (leaf 3211535)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3457297) (leaf 3490065)) (.fork (leaf 3358995) (leaf 3227927))) (.fork (.fork (leaf 3408153) (leaf 3424537)) (.fork (leaf 3277083) (leaf 3326235)))) (.fork (.fork (.fork (leaf 3359007) (leaf 3408159)) (.fork (leaf 3473695) (leaf 3490079))) (.fork (.fork (leaf 3522847) (leaf 3178789)) (.fork (leaf 3162407) (leaf 3227943))))) (.fork (.fork (.fork (.fork (leaf 3309863) (leaf 3408169)) (.fork (leaf 3424553) (leaf 3457321))) (.fork (.fork (leaf 3375405) (leaf 3391789)) (.fork (leaf 3440941) (leaf 3457325)))) (.fork (.fork (.fork (leaf 3522861) (leaf 3359023)) (.fork (leaf 3408175) (leaf 3457327))) (.fork (.fork (leaf 3506479) (leaf 3522863)) (.fork (leaf 3359031) (.fork (leaf 3178809) (leaf 3211577)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3309881) (leaf 3359035)) (.fork (leaf 3391803) (leaf 3473723))) (.fork (.fork (leaf 3522875) (leaf 3350935)) (.fork (leaf 3375425) (leaf 3408193)))) (.fork (.fork (.fork (leaf 3440961) (leaf 3473729)) (.fork (leaf 3506497) (leaf 3522881))) (.fork (.fork (leaf 3547567) (leaf 3195205)) (.fork (leaf 3211591) (leaf 3162443))))) (.fork (.fork (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3260747) (leaf 3342667))) (.fork (.fork (leaf 3211601) (leaf 3244369)) (.fork (leaf 3424597) (leaf 3408215)))) (.fork (.fork (.fork (leaf 3424599) (leaf 3539287)) (.fork (leaf 3359067) (leaf 3178845))) (.fork (.fork (leaf 3342685) (leaf 3318163)) (.fork (leaf 3408225) (.fork (leaf 3490145) (leaf 3514795)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3539301) (leaf 3211625))) (.fork (.fork (leaf 3359083) (leaf 3391851)) (.fork (leaf 3457387) (leaf 3539307)))) (.fork (.fork (.fork (leaf 3211631) (leaf 3285391)) (.fork (leaf 3408241) (leaf 3457393))) (.fork (.fork (leaf 3482023) (leaf 3252619)) (.fork (leaf 3449251) (leaf 3187075))))) (.fork (.fork (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (leaf 3416479))) (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3506557) (leaf 3539325)))) (.fork (.fork (.fork (leaf 3383707) (leaf 67)) (.fork (leaf 195) (leaf 1105931))) (.fork (.fork (leaf 9663807495) (leaf 10200743943)) (.fork (leaf 10201653272) (.fork (leaf 10603446279) (leaf 10604306462)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 11274616839) (leaf 11275395112)) (.fork (leaf 11677319175) (leaf 11678048302))) (.fork (.fork (leaf 12080021511) (leaf 12080701492)) (.fork (leaf 12885426183) (leaf 12886007872)))) (.fork (.fork (.fork (leaf 1105999) (leaf 1695879)) (.fork (leaf 14227767303) (leaf 14228185172))) (.fork (.fork (leaf 15033171975) (leaf 15033491552)) (.fork (leaf 15301640199) (.fork (leaf 15301927012) (leaf 16107044871)))))) (.fork (.fork (.fork (.fork (leaf 16107233392) (leaf 16643981319)) (.fork (leaf 16644104312) (leaf 16912449543))) (.fork (.fork (leaf 16912539772) (leaf 17046683655)) (.fork (leaf 17046757502) (leaf 9663807499)))) (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 10603446283) (leaf 10604339230))) (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12080734260) (leaf 12885426187)) (.fork (leaf 12886040640) (leaf 1695883))) (.fork (.fork (leaf 14228217940) (leaf 15033171979)) (.fork (leaf 15033524320) (leaf 15301640203)))) (.fork (.fork (.fork (leaf 15301959780) (leaf 16107044875)) (.fork (leaf 16107266160) (leaf 16643981323))) (.fork (.fork (leaf 16644137080) (leaf 16912449547)) (.fork (leaf 16912572540) (leaf 17046683659))))) (.fork (.fork (.fork (.fork (leaf 17046790270) (leaf 83572547584016)) (.fork (leaf 86871082516496) (leaf 92368640737296))) (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 105562780467216) (leaf 9664323600)))) (.fork (.fork (.fork (leaf 13892714512) (leaf 123154966773776)) (.fork (leaf 131951059927056) (leaf 136349106503696))) (.fork (.fork (leaf 138548129792016) (leaf 139647641436176)) (.fork (leaf 86871619387416) (.fork (leaf 92369177608216) (leaf 95667712540696)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 98966247473176) (leaf 105563317338136)) (.fork (leaf 10201194520) (leaf 13892780056))) (.fork (.fork (leaf 116558433779736) (leaf 123155503644696)) (.fork (leaf 125354526933016) (leaf 131951596797976)))) (.fork (.fork (.fork (leaf 136349643374616) (leaf 138548666662936)) (.fork (leaf 139648178307096) (leaf 92369580261406))) (.fork (.fork (leaf 95668115193886) (leaf 98966650126366)) (.fork (leaf 105563719991326) (leaf 10603847710))))) (.fork (.fork (.fork (.fork (leaf 13892829214) (leaf 116558836432926)) (.fork (leaf 123155906297886) (leaf 125354929586206))) (.fork (.fork (leaf 131951999451166) (leaf 136350046027806)) (.fork (leaf 138549069316126) (leaf 139648580960286)))) (.fork (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 105564391079976) (leaf 11274936360))) (.fork (.fork (leaf 13892911144) (leaf 116559507521576)) (.fork (leaf 123156577386536) (.fork (leaf 125355600674856) (leaf 131952670539816)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136350717116456) (leaf 138549740404776)) (.fork (leaf 139649252048936) (leaf 98967723868206))) (.fork (.fork (leaf 105564793733166) (leaf 13892960302)) (.fork (leaf 116559910174766) (leaf 123156980039726)))) (.fork (.fork (.fork (leaf 125356003328046) (leaf 131953073193006)) (.fork (leaf 136351119769646) (leaf 138550143057966))) (.fork (.fork (leaf 139649654702126) (leaf 105565196386356)) (.fork (leaf 12080242740) (leaf 13893009460))))) (.fork (.fork (.fork (.fork (leaf 116560312827956) (leaf 123157382692916)) (.fork (leaf 125356405981236) (leaf 131953475846196))) (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 139650057355316) (leaf 12885549120)))) (.fork (.fork (.fork (leaf 13893107776) (leaf 116561118134336)) (.fork (leaf 123158187999296) (leaf 125357211287616))) (.fork (.fork (leaf 131954281152576) (leaf 136352327729216)) (.fork (leaf 138551351017536) (.fork (leaf 139650862661696) (leaf 14227767375)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 14228774996) (leaf 15033172047)) (.fork (leaf 15034081376) (leaf 15301640271))) (.fork (.fork (leaf 15302516836) (leaf 16107044943)) (.fork (leaf 16107823216) (leaf 16643981391)))) (.fork (.fork (.fork (leaf 16644694136) (leaf 16912449615)) (.fork (leaf 16913129596) (leaf 17046683727))) (.fork (.fork (leaf 17047347326) (leaf 123159530176596)) (.fork (leaf 125358553464916) (.fork (leaf 131955623329876) (leaf 136353669906516)))))) (.fork (.fork (.fork (.fork (leaf 138552693194836) (leaf 139652204838996)) (.fork (leaf 125359358771296) (leaf 131956428636256))) (.fork (.fork (leaf 136354475212896) (leaf 138553498501216)) (.fork (leaf 139653010145376) (leaf 131956697071716)))) (.fork (.fork (.fork (leaf 136354743648356) (leaf 138553766936676)) (.fork (leaf 139653278580836) (leaf 136355548954736))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 17] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 17, 33] (by decide)),⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 35] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),⟨(m.sepC 5 (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),(m.upC 5 1 [7, 1, 13] (by decide))⟩,⟨(m.upC 5 1 [7, 13, 37] (by decide)),(m.upC 5 1 [1, 13, 37] (by decide))⟩⟩,⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.upC 7 1 [6, 5, 23] (by decide)),(m.upC 7 1 [6, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩⟩,⟨⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 1 [8, 11, 13] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 25] (by decide)),⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 1] (by decide)),(m.upC 9 1 [11, 13, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 13, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))⟩⟩,⟨⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.sepC 11 (by decide)),(m.upC 11 0 [9, 15, 27] (by decide))⟩⟩,⟨⟨(m.upC 11 0 [15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 3] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 44] (by decide))⟩,⟨(m.upC 12 1 [13, 8, 44] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩,⟨(m.upC 13 1 [12, 9, 29] (by decide)),(m.upC 13 1 [12, 29, 45] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [15, 9, 29] (by decide)),(m.upC 13 1 [15, 29, 45] (by decide))⟩,⟨(m.upC 13 1 [9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 6] (by decide))⟩,⟨(m.upC 14 0 [12, 10, 6] (by decide)),(m.upC 14 0 [12, 6, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 12, 46] (by decide)),⟨(m.upC 14 1 [15, 10, 30] (by decide)),(m.upC 14 1 [15, 10, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 14 1 [12, 10, 30] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [13, 11, 7] (by decide)),(m.upC 15 1 [13, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [13, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩⟩,⟨⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 19, 21] (by decide)),(m.upC 17 0 [16, 19, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 21, 49] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [19, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [21, 1, 49] (by decide)),(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 0 [19, 22, 50] (by decide)),(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩,⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 50] (by decide)),⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩,⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩⟩,⟨⟨(m.upC 19 0 [18, 17, 51] (by decide)),(m.upC 19 0 [18, 27, 51] (by decide))⟩,⟨(m.upC 19 0 [17, 23, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 51] (by decide)),⟨(m.upC 19 1 [17, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩,⟨⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 17, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 19] (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 0 [22, 19, 31] (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [21, 19, 31] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [19, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [19, 7, 55] (by decide)),⟨(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide)),(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.upC 25 1 [27, 29, 17] (by decide))⟩,⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.upC 25 1 [29, 17, 9] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.sepC 26 (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 26 1 [27, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [26, 31, 19] (by decide)),(m.upC 27 0 [31, 19, 11] (by decide))⟩,⟨(m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 19] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 19, 11] (by decide)),⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.upC 29 1 [25, 21, 13] (by decide))⟩,⟨(m.upC 29 1 [25, 13, 61] (by decide)),(m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))⟩⟩,⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩,⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩,⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩,⟨(m.upC 34 0 [42, 50] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩,⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 53] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 53, 5] (by decide)),⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.sepC 38 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩⟩,⟨⟨(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 35, 47] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.sepC 41 (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.upC 41 1 [43, 45, 33] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩,⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 11] (by decide)),(m.upC 43 0 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 11] (by decide)),⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩,⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 37] (by decide)),⟨(m.upC 45 1 [47, 41, 13] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)),(m.sepC 46 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 42] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩,⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 47 0 [45, 43, 39] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 39, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.sepC 48 (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 49 1 [51, 53, 17] (by decide)),(m.upC 49 1 [51, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [48, 54, 34] (by decide)),⟨(m.upC 50 1 [48, 34, 18] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 19] (by decide)),(m.upC 51 0 [50, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩,⟨(m.lowC 51 0 [50, 55, 59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩⟩,⟨⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 48, 36] (by decide)),⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 50] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [52, 50, 22] (by decide))⟩,⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)),⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 39] (by decide))⟩,⟨(m.upC 55 0 [54, 51, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 55 1 [54, 53, 23] (by decide)),(m.upC 55 1 [54, 51, 39] (by decide))⟩,⟨(m.upC 55 1 [53, 51, 39] (by decide)),(m.upC 55 1 [53, 51, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 48] (by decide)),⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 25] (by decide)),⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [58, 51, 43] (by decide)),(m.upC 59 1 [58, 43, 27] (by decide))⟩,⟨(m.upC 59 1 [57, 51, 43] (by decide)),(m.upC 59 1 [51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),⟨(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.upC 62 1 [60, 54, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 62 1 [54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [61, 55, 31] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 5 0 (by decide)),⟨(m.bitC 5 1 (by decide)),(m.bitC 6 1 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 7 4 (by decide))⟩,⟨(m.bitC 8 0 (by decide)),(m.bitC 10 2 (by decide))⟩⟩,⟨⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩,⟨(m.bitC 12 3 (by decide)),(m.bitC 12 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 14 0 (by decide)),(m.bitC 14 1 (by decide))⟩,⟨(m.bitC 14 3 (by decide)),(m.bitC 14 4 (by decide))⟩⟩,⟨⟨(m.bitC 14 5 (by decide)),(m.bitC 17 0 (by decide))⟩,⟨(m.bitC 18 0 (by decide)),(m.bitC 18 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 18 4 (by decide)),(m.bitC 19 1 (by decide))⟩,⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩⟩,⟨⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩,⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 21 5 (by decide)),(m.bitC 22 0 (by decide))⟩,⟨(m.bitC 22 1 (by decide)),(m.bitC 22 3 (by decide))⟩⟩,⟨⟨(m.bitC 22 4 (by decide)),(m.bitC 22 5 (by decide))⟩,⟨(m.bitC 26 0 (by decide)),⟨(m.bitC 27 0 (by decide)),(m.bitC 27 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 27 4 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 28 1 (by decide)),(m.bitC 28 3 (by decide))⟩⟩,⟨⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩,⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.bitC 33 1 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),(m.bitC 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 3 (by decide)),(m.bitC 36 5 (by decide))⟩⟩,⟨⟨(m.bitC 39 1 (by decide)),(m.bitC 39 2 (by decide))⟩,⟨(m.bitC 41 2 (by decide)),(m.bitC 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 42 2 (by decide)),(m.bitC 42 5 (by decide))⟩,⟨(m.bitC 44 0 (by decide)),(m.bitC 45 0 (by decide))⟩⟩,⟨⟨(m.bitC 45 5 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 47 1 (by decide)),⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 49 5 (by decide)),(m.bitC 51 1 (by decide))⟩⟩,⟨⟨(m.bitC 52 0 (by decide)),(m.bitC 52 1 (by decide))⟩,⟨(m.bitC 52 3 (by decide)),(m.bitC 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 54 1 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 55 1 (by decide)),(m.bitC 55 3 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.conC 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 6 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 19 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩,⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 25 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩,⟨(m.pairC 2 0 31 0 (by decide)),(m.pairC 2 1 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩,⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩,⟨(m.pairC 2 0 49 0 (by decide)),⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩,⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩,⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩,⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 19 0 (by decide)),(m.pairC 4 1 19 0 (by decide))⟩,⟨(m.pairC 4 0 22 0 (by decide)),⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 25 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 0 31 0 (by decide))⟩,⟨(m.pairC 4 1 31 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩,⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩,⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩,⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩,⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩,⟨(m.pairC 7 0 31 0 (by decide)),(m.pairC 7 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩,⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩,⟨(m.pairC 11 0 14 0 (by decide)),⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 31 0 (by decide))⟩,⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩,⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩,⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 25 0 (by decide))⟩,⟨(m.pairC 14 0 31 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩,⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩,⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 22 0 (by decide)),(m.pairC 19 0 25 0 (by decide))⟩,⟨(m.pairC 19 0 31 0 (by decide)),(m.pairC 19 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 41 0 (by decide))⟩,⟨(m.pairC 19 0 47 0 (by decide)),⟨(m.pairC 19 0 49 0 (by decide)),(m.pairC 19 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩,⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 31 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩,⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 25 0 31 0 (by decide))⟩,⟨(m.pairC 25 0 38 0 (by decide)),(m.pairC 25 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 47 0 (by decide))⟩,⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩,⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 31 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 38 1 (by decide)),(m.pairC 31 0 41 0 (by decide))⟩,⟨(m.pairC 31 0 47 0 (by decide)),(m.pairC 31 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 55 0 (by decide)),(m.pairC 31 0 59 0 (by decide))⟩,⟨(m.pairC 31 0 61 0 (by decide)),⟨(m.pairC 31 0 62 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩,⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩,⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩,⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩,⟨(m.pairC 41 0 49 0 (by decide)),⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩,⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,28589718409229,46181904453646,81366276542479,46182978195472,81367350284305,151736094461970,81369497767955,310099059052564,327691245096981,362875617185814,433244361363479,362876690927640,362878838411289,433247582588954,433251877556251,332092513292318,464033908625439,340889143185440,464034445496353,85771840229410,367281180872739,376077810765860,499223113076773,19596021798,27651706919,23354118184,27649085481,55572729899,57720213548,62015180845,57720410158,62015377455,62015639600,57718050865,62013018162,230919187501108,459649822396469,477242008440886,512426380529719,442056560644152,512428528144441,459649820430394,512430675628091,477242006474812,512426378563645,398961164933269543421546559,55572860992,58794086465,63089053762,55033827395,63089119300,63089512517,63086891078,34536232497912903700552,204530908565577,239715280654410,178141553659979,204529834561612,239718501879885,204529832726606,459650896138319,486039175204944,521223547293777,450852653797458,521227842523219,521223545458772,21745864790,25503961176,29798928474,21206896732,56109797470,59867893856,64162861154,55570829412,32174977212080062009445,208931102888038,477245766996071,490440443531368,543217001664617,477245765029994,472846644777067,490439904563308,543216462696557,208932176760942,204533591281775,490441517404272,490440980271217,490440978436210,34536448719079703908467,244119770468468,230925091967093,244119231500406,525629111111799,512434432610424,525628574109817,508035312357498,543220758188155,244120844341372,521231601340541,552018464051326,521231599505535,525629646016640,31947657345,33021399170,31410196611,31409672324,31408623749,31947067526,31945494663,33020809352,26577834122,26576785547,22281818252,66311590029,67385331854,65774129295,65773605008,65772556433,67385397394,66311000211,66310475924,67384742038,67384217751,67383169176,60941766809,60940718234,56645750939,302267762492004626020765852,274909317206173,274909316681886,257312835670175,556419732115616,547622564827297,547622564303010,547622563254435,556418657849508,556418657325221,538822176313510,538822175264935,538817880297640,560817778692265,547623101763754,547623101239467,547623100190892,560817241297069,560817240772782,560817239724207,543220758712496,543216463745201,274910926442674,270508584964275,270504289996980,560818852565173,556420268658870,556420268134583,560818315169976,560818314645689,218839483159155665702949052,379611858025047785011482814,35421892403824187412673,25962752021863400147132925538177218,275658258667057333818495172,311907879299243541086212294,23909610725211147210951,2416152777,4026765515,6174249164,10469216461,36780085455,38390698193,40538181843,44833149141,3490025687,4026896601,7248122075,11543089373,38390829279,41612054753,45907022051,129756063437028,129756062912741,402469848453350,398071264547047,398071264022760,402469311058153,402469310533866,391706724319651455163306219,31289353326164871090412,33650680682787769553134,394124871286943072905269487,33945864629959086248176,191337842970865,186939257491698,472847183614195,481643276636404,468448598135029,481643813507318,472846644646135,481642737668344,235322603573497,222127925072122,508035851194619,516831944216828,503637265715453,508035312226558,25962752060549764190503219527389440,25962752060549764262585005237047554,110874169603,86178107652,26714110299565811962118,37635807919851809476874,379619974628471217820340492,93181881081063554290827707446968378520659747344655,257527913381994995692802321,2079954478262363281442927644946,276870726549865660946780436,104431063317,111947911447,114094936344,29856974723800339790458176694391065,473913975381508598435877146,2476177510334555939557612818715,494455678061052546466844957,116243075358,301056917940763964056211744,2416735832577565334771339530529,291385511383846930658562339,36750364204313750999333,20771653705709708026163038458679590,295010370147117758516138280,33650536567599694778665,291386101679666085457367339,102284235053,110874038574,2436495720376259463441191375151,297423793991242605182685488,309521760167592166357209393,308311653576219430940381491,28042366043830084112693,229723062631056051436032310,30550979072081988686139,102284431676,3773395991840173693419877044541,696981374102783336584288512231770890441022,3119763651097492908273139454271,696979375635865440794415236090395668844864,83086161844304760700203810415336296771,478750269027835068952154436,1176138162766888997800771006289238808531272,102285480266,3819501137640591692,305886569966464981196738893,2535609512110016986025940717905,295004909280271238586569043,308304126367774272855937364,2525627403204806843238224007509,162185370026511246986551563982979010902,267199172274832460008264024,113022505305,2535609513438380717716632736090,37783417958417406103900,309521760131528172886528349,2535602258997640921872994177374,2466236504464184582819367489896,470287788290532664729211242,105505984875,20771653705709708188292620749050222,8600633083084023788327799076557168,470277161668759962972721521,67797605706495997883648211980384342389,309522645683378482124132726,3119739471842978618173023195513,664302963572076130396118206641637491347834,2535602259293131225968621687164,102283776382,680645826161727554313344698854611398824320,1992894264339822927009259099388007521128836,2416744297419774144189433155973,309522645683402684265075078,20771653687573164220604610439745928,83086648552810605844948581005076337034,696981374102704108421036125896660724355468,27009186215327559356813,105505788302,309521760077484981921517968,170161387157184808187556202357419348374,37192869928888724754840,301056475002715806500065690,309522645611327497235796381,309522645665370692764242334,20771653702081897369456455469699494,25475914766627096899847914416869799,37783526058004213338537,102286004651,2416740668280843793302265926060,111950074285,490058454424423880722961258604829010432430,309522645737421677652578737,2535602259293131203978389131698,3525801946881099906468214346163,114095002036,295012731672674566863458741,2535609513438380746302056534454,2357267556681259363553881133495,1881880445346907620353327534520,309522645665377284733538746,2079960525695456527984223687099,2466266734841771506305476989375,165507466301828424719526007485348647360,34536232493505190302146,2466237713242430244858865783235,2535609513438380695724521132485,25962752021863400147132925269676486,2436495720376259463441191571913,2466273982050450724810612576714,308303240906033336071000523,37634654943360616010189,114094805454,2535609513438380711117683921359,309522645683349892941976016,309521760131528172617109970,295011697718145550341771731,696981374102783336584288512231770889916885,37192671561568915329495,301056916553430933890142681,302266581756288516842918362,37192960000856571285981,307104350853677382780359135,309522645611314291016176096,304685908918637764114682338,33650104160455031427556,36602664210315653419494,30830530399284500837764638853992935,37783526084399740719592,301058836456188620449812970,250274653576205597506572781,3773395991840173693417729036782,70456386216624323759461067773664432626,309521760131547963826409971,2535602259293131199580342620660,115170382325,2436495720376259463445487063542,116242420215,3773371812585659403319759999481,479948568225676996370371067,301058541254246842370396670,309520136421713129636827647]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 978235798675807316404782047941224764887401302640000963476155343041313297425273670262917808551160725204598280606564679464175651733060149687010684011200744265857830344526114270574921427189196664236172935777525448392471762987908657177960439888627962064295212746774952130470366760175419019626225025658001869382875842605931614980663555150136532241247783375647283383666787826489099773937514566189966420396412550766228770133642617998357721637173926030184800603601006774327967982055722367047515842665929930226420022637116406872462952061805315694422514609910661128124081204339352030798954292074257315374144702722167573789531076541730866820766993768185733575190578888486203479766655020787650017199955802417689402505739942149251069403606997062344078696166420512185925842616433925837394417903262452976550661271139725361517047228662549645693619270783326071995873318128148135486848428958565523770707336754428643728316054869476351536519030814358470598984484581132749820051368590623884511508293304732520418427545682666305686506427182053651322765096597873598147351809174989076109538358182994633106800911152046910893436806073018393394676972473813645895304262361233829462127885089882021029338984190444928578213719068009989669712310891785852647682634218131124373323804811307115204762830422758949629066371716689672543397460506953105416342766177514708260650880692357718776209331732078302766975668903767597720608133076965542806664066766457598755463506131811455334502993165434074035035568159255067887126131326399638260091930043973917689214231817960911172836232926736409788362666084904804931590607358478153758795066263805370308382320506975708341731690623508292465698509764881254012341912267327283845151662361065022688479014673147500452627171815017926524149003026780936798879485562005634590809777191933892217877931592072347652302797269009158212831502404344485174366494675770228897604703081748057199107280106479976930968660153058256672293368112623198460714379673065626607690208674549895608615216392030607972721138918052498078734136008623348743949066187093594475101474657920462117120508933368436497149069689220977755133228407975755696828113142193316223183693908435296738261524902904915031013428090944047598657210668017711410028162097211163372983158197464594968236373920588158530414050381004538952940288784663246688329437474332924208865551408220431143760290753065283241037699797334321051725249604418490688029821367888456027683681313992654875576405417372887960674366810524452127560685901452584718519373602336402543294791375606229923967537772303557050095065362769657287191887096322139545374500606390668493278683117689812378463044374317323878825401541549955936611095567596183217464791036306413646571300861332843927383905660811862277383498326391289765991556931886855094845403606919659840913243364703315329999915950948320768746536911479014238037826424746891271898820206107253820689426370633118870201927060737518177135633296904862423319633365210433688344949881799455452706690803575198633210767629397549950400236886778282076023174511455502938658592944492516418216307814965101172658121205186818130306895262377312877083793728115354855964713922073900103649957436736536557129843554657403593704259468760514379961276386822455448241891001189855914987514745865287954657523154847436028009784173925339767273566377226683926085256187758435875354554339317204567170790719454348263305979848330251825892687766751467764666254481823350543564458877883188272138726578934870477770328364630123970693097047477441920494846855430482462316777913151085705089592125654612197270575866487452802902186923066144899532038098236014982012496099369921100738420047096784783385885594135406653815498513010862312325480481449096635457883362580746565485296097341896157228871441554549660886209234821478056660075266136706010524424405582396621774451378386427154498126573771228133386107292909448583664321460781292226108714878973552089620425568989822249215250905753678020758694517766956803098792298813663237879753108061146025610732486952390902705270706297436083589671238333601748180012604455472435143944623639319898515827576454556765078050869470021392270478673192840328394173329991492074597247191983610329283306510966130747623602113863603108131993954510135197689966768047382858200911951033228629507993804958893458243319019851913464003854659803138117992090276200450)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [297423793991242607867564547,20203666990507369752329023168352780,70457359891139638563532955323616924175,110873776656,25475914766627096899847914417197591,84567101977,3119741889989765757008772010522,308312981777792938081489435,24502240263406274219370601326875164,4248764971648702732978275488285,114097164830,37635771961429442105888,696981374102783355927101626065835537732129,2436488466673677722497690833442,2535602259293131190784249074211,276870283918123871910335014,116242879015,3773347633478683026015574561334,309521759464795296782258744,2436495720376259463445486867001,680641837828544599656069614922436250604090,2436488466673677724694029636165,696979375635865440794415236090395400507975,3109780340941191465814249509572,3763492480381300654490599133894,111947453145,3179160593728676871368181158619,309521760167611944681116409,6277856086176974940674240091458262183638393211640515826437,113021064016,86177518417,6277856086176974940674239117625302639558287680595050271579,3763492480381408776077034001284,30551267089131141829578,6277856086176974940674239117595584816206065681048286565347,36749337333016075899885,2466242553816604007516521403375,64283799626445787996619157932764099685704325817001559671084021,51428197057961778714003366851343030882060083657644370885514238,137590676336204516737522531352515122175]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1113466849870811473163619625200047099306958943796587126367558886992127585185779517525169577698049347623670781387721624701678268806482829836004839694218799822970432943973989216751300028609130296812778943569003039139105023445942474074851791966784605756080729653107437420091889199095465031210341259933307908109015350868239907839747811888340334000601174251871779182359671668644235045587392333387089820162820123308575336238381747189791599146858355235061728163896317729696236664087392177844994406155632451514550772775947048963521370204748736579172710627143874840572716062153143713524442190028317399043461977467645422935811677135262765340762618571889515482382170793431884360806668079772215818337586268594988622382126602845072812983666173743916815352940623648595853591135827280980390974948182035781366154209539619738089693912640853885466447684508597050616977033399396463593429604641302221286952483001733804221931065227654625690704879771734555920057571286605335507736087763349168203307416372962427580409724549368487226503764125700903814633698053914732877640554140140147080499916567225622384943096147783891319353929590550233568967093826487005900715822499431593805110428850603552005209138195832237934635925937930204835926053563597097861153373679574362751189317180020475712187642074129844471597566304183667555480900096199968987186904494800572252414514070815088438392310284011578141717974254740885541045925245659195848706698517121767343837990024308044543606525458246032441211848145974377688340859292549849551849027720209251525211727594052572239202982223712403771963786279669768308040153313943845193434800371618800888439310512837988659315303389052262364762195169278338971020039506334402980799508769798831123193347864295795372154277906738518626395149473461389067839502867021746852608257019587585860585139226757574890071738235499234280230651546631718099264266055266797096573345227067548279978514277710358240932070698568427698710455903244248977197329997130446964214655302114910738980188873624151581568056118398471114505937586492392429547693756595407006073280874904500046746600605111094023052870998828042474054345368885775504474518114140679272123469473674349268270713853706782448327974343202879365115751234057637097542010222368887204321974868588464375530418584844462087940098153326326447623554515247945942361127283289948910133666885434720058846350556871581543010693940305669160871668785282431233768394404238043699095911520391898592946840522758874830799423205252547375643484862376323761737898285631226462286952338616135423351014486307462488791856104110621574257620777605387524880284275218657628136912444896210194816739402311904412808370859639753354901240018347628592166623155138767954366624546756131665208474495211195811615340264918916659775038770332329303701172755541900720925983606347524676721377540388363824706114456495190207823941036026130282518692823234155638500981160445102122284734342606749115583184853875690126382380575767255804935149287319860290529251285547724871041231015133568)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [257527470516024240295744547,114094019720,309522350517430315079472265,113020540042,110873253003,251480184924657298249782412,2268127411667032521142139196558,2416716485041508486718147040399,1822468994867658184605565195408,93545338343163036518019894295411608179596921836690,696967412583903376551116235834102146798740,305893801864919384413312151,34831632655246777521305,25475944477188039748974511996179610,3773395996563080669823899800731,696981373615926283982748220930853237167260,111949288605,156867484428278604078075700368811660449,696981374102783355927101626065837685216419,32470161148251430589606,99063207081,3179184780067605682467221542058,696973397761173752458366480077895551161515,3654553748068777187027413111982,299847252287594820502066351,37192743583977506772145,5709671402691565407028321741493552573827749045,696981374102783361978372380764608531010743,116241962168,299849023175008303359235257,696981373372557184243365230428445708784833,2436495720376259463439580763330,23909826915584906826948,297423793991242611088889029,28337117550869238256839,33649779844097590301897,35420667275173707650251,36601258895891119215821,23909718829193849738447,696981373615926245292694270235690526577872,680641837828544597238070203575607013545170,33059484033738884519124,32321614270791040505046,30830530399283615339889356766090455,25962752021863695313034906650055896,696970071039894946381681397786508253992153,25962752079892577412450068075025626,2436488466673677744489534002395,37191554706249824998621,34240472037204135482591,3773395996563116707419159270624,301058836672403184003355873,32026394321216353146083,25962752021863695313034906650318052,37486702611429177890022,30830530399283172113628429471356135,459410703171527897864082665,276872350151616307126080749,25962752021863695313052498836493550,696981374102595161235836397127582000616690,25962752021863695313052502594983155,421299188261089483122634673634331122336549008493700611694002607348,421300192425730645608323431389225277759263592595719952641331467510,421300192842632296295466587962548016031975389637997702607040582903,421297379940832281931180846376662915620235187143791881312592631032,421297380676519947168667389045737188908740741480905344878252561657,51428123617904954418597550096655248130851068588598130059416827,51428270737476877543927952497969854560532695987553859685225724,51427657640486404531012866335281158702561976891478441259865341,421297380308646178977618906420171421734691347879152157835283305726,421294166408064674394790149031378998399504134334493267168199087359,421297581396640935996553683619101958968576013983528457630234612992,421299188334685194986829225581194300131178536186522240423069914369,421300192450265541501426808026022825981629317619755575538548643074,3451282953047354493963412051115738523337871870794179487934097493759235,3451282950033904230422287944047544613678951556430703116329548374250756,3451282952243909985773336923947295471033772927330426679806392188441861,28272909926678145190130447218805127353924054119672328677288478025570489606,3451282953047354520898887093292585525294369411463895935708223768007943,421299188530832643557857142234763108755275297293165207876485420296,421297581396596030627862035813885687530812271925683166234138809611,421299188261089490795652106777150139518593651822260943446097696013,3763492480381408751883483223311,2228553225847157128276899796240,3644650234838908650420291540242,32174472690159508329747,33945143970446965806356,34535655966783267247381,27451890065298370401558,34535655962384952005911,29517817271173190391064,31583672463447323907353,36750039967126250624283,36750112020318482076956,340930363327552033328272669,442485446296811935570007326,336094070185619924984599839,324003335781555780356019488,442485446314837330271343905,355439244482743809409619234,355439244482730615270085923,406215605402765844656952612,406213243949297436000261413,297422908529495076428682534,308303240906033340366492967,279289906697023172663088424,3451269786600415295151491611633104532476833736039633665032945080374580,297423793973223807016080694,493257378863210619048629559,4120007117861997082942353642808,4278463442890525758129441543481,4278468280955347790035913348410,4090253029095270880087980479804,4090301392622498481251604567358,4090301394983969988251246466368,4209143638755366494641562391874,115167761731,115168220484,4129915476241102157048018441542,113023030599,4169524719433412293938318611785,116242486602,105503954251,475112864947218479671547213,475123491568991181428036943,106578023760,106578548049,484794898125908214825686355,489619974782594029768021333,109799380310,51427755732175102862551888878333894130720835214709499387876695,51427755732175102862551888878333814902558320950371905843926360,51427755732175102862551888878333676253273920987781117142013273,51427755732175102862551888878820691768249103870968631804728666,51427755732175102862551888878333775288477063818203109071951195,51427755732175102862551888880199895621297417459797044892177758,51428099059071858264680068440120571499011136317240756225348959,51427755732175102862551888878333606921369901947452925863695712,30255578934535570724193,34682797512225863112034,4863988756925355365,6277676490278620856236630154866035677327410319556192146792,6277676490278620769123678554422597182880196868236322968939,37783417951811477476717,32470161148247404025199,3451284597949457225024803576777831097728721313316159682561134283887987,2416677798529620899475105158517,35420883269812655396215,897986070980790432665326748704344868022670013302510972,421287737822105289148925970844786300305046867385495310716070434176,24795342688717003560325,51427657640486404531012866336092682867675272218406912750163337,3451292824065805150597255072351691477288264786815791664717140719998346,421291755240793684806675697080808263352283308545854463833424696716,308303093296032159240263056,302264220284781501363099025,3819512132756706707,2416735833167861145145346495892,1043089252366048525254195486054836422750875648357392073706077828332196432977836621990741841303,20447046011897116604632826269275545,308312981777792936201655706,25680461966938727683484,504140958497269177328211357,421297581494720652073472207884939087038626398537090329695426614687,37192960029468036306337,286545674791597047582168483,28272707715560011687842735539907947904360418997441274346296463864339273129,295011698492852656843920811,302267467019816075650635183,2416739461273719753907621893554,27156778182317086840244,51428270749450960458580040106812634491456888484552715816834486,15543241090885557458686645149376840250774761226865822285195473192125646289065498547640,2436525944407211570107343934905,2436488466673677744489534297530,34978377824552296486331,421300393979633982258667114231143373371231890408710594310780130748,421299188261113437499979773621464906894577708119538005900814357950,290175256731989884867220929,169497016617535866885980766130150708675,166173297343346817027320409715485775300,696981374102783355927101626065837685740997,34388838702500582397382,17039056439585241680703883554952647,28883389355890008650011861386040777,2535573241531253212169137591754,421294166408064675490916377029556187052267758871705531910148494796,2416720116099134432634810799565,2387020430027524740010880538062,71783180135054858235495241966531974610,30830530399283615123716574652306900,2387020434898185801986774013397,2387020430027524740010880669142,680636517184281176642360187802761217316312,299849025048558531348534746,421294166408073653860849910098908441839116343177366033217743132123,421287737822105291341178426841140839929279329968354357922053395934,6277676490278620888917694273122931063019749142947761133025,36306615475246240863715,299847992103104139846981092,3109852882245806566348700849637,2268127411667122595333709862374,357857391305911442713318888,309522645611320897482626539,421295974360472057022169606916859136630589961971090079621552969197,3451251684643919689110292599792259752850135276234269213689768939263470,295011108088942715088803311,2535609513438380746313332135408,2228552016921805903403476981234,421294166408064666356397306556499108993924862697660918204118504947,2535609509748491449034037270004,421292157171473160444327270151595246131379860866851358242340509173,2228535091960079097015898346999,22068380863841420033864592078935544,309522645467177120492656121,2238416850724183394544560215546,37045314008291889780220,272041074704264614342399487]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 301965505832941770506160822452465773947102810903894807063596908297424185765313752436359998581797456806573140696429610320918614627604802402909455207496990160558100416745732191510476425416742185690672785180442633819796116678377725926703213977904053573613004287450660797306238498819506489906480775072721016466983627808979394938270306252787568854451308245598908686416545078369473839988116830141053769178216524406119332449419323021179247579186195368314885227806812762172942284556734411082125913990441095108419288931700983200974355769240934246636552757142767079589181828436304764877411752409261909410397297165303704277333850658124615139378480341507039838116458190897801995017748019175049396435884251509631907900417064006916278189577797756684423355672373201807607733880444411999231809878331687885666089642795217540936981732216172531065547237899818788759393829450416102913563966922147028571427173511907496030102822762965481880942372370198395248720715145684436755580412875727939169340055240678314212559580087910564703054887455948358695923882332950294231981731483246842758621928861070996182285988229323073911911645942645812572833042149349324420583770052395356721985894618243651548301173991381378737756095714231570227696298591776584574767097137709375993644299300084983310170870828195067130301420898201266459265503473776507986624156983654160548257103844417498111122939492956437008019961374630355702313930656454472304837558569271450995372629525310564581660226687706705612221089241756621303590592774235833566731048235596651686923385152359661760658059492530159553543477097255583210602508381322094114223262480424965828268873673600655940913874942222402493361797845797351721041477194594147244361495974593849661590173140267451964484868160536445266699570316849913024349516835079957087857601111616653269607487571562467848482646224620361402847377388482568864762045412337890810835598080049671710628215422197583483516695974200541903131609090054582270638782618889454434255234672994366522709357279502164071814590646498936112184191020070686377499493639999541234592666951882516723849566944007652622876073072371499937486480600425032277551564954718806686342576158240446670298859340358692129753827808950039632243327482608818211313412019756302508683546313479476582925373608727434596162824390431155489262154021949942279998935197021927937688120934134413601666049032305580261436426989963494159604812351220056312686106055627984384585922096342700162116374874943685303692014942506530828523957842048689885684947726553594686619875422053559507886263389806813897560569129832073829968768245493293782125253600050910699366190446495894822130042884391962071855103442768307162112657248982645052407746763282606353255566928988830764725328888481843350094988154030917053369729972730977027167329723457802104430181294908837879159757467458040862140655174168593653801434557318841247513493449556991119215373536565129922775914946214228192557889139722930399030200212254271505937246635989366023054969000943331633459681033136939006847364087448040540325597831202276574775510406645376336695628749439242821227011192125917799019853142811460901814504460993707064116477660530748590009363693705787642251700587963577609681589770890773730114311050998070771103450285481943220935880619150257141612476521705392064041404830327615293379535612192754324833663359108655734513556660054089674112537106772042441659332879968528204697322004690004198045223369000151244086362284206007593630726911674006245564328443417304291419395957973884181432264853899139426862610912996442359836724843424032856579769575863267302140112499530458744492582801951135882769307041631627209742367020045713419512015600674604585754490368600833171310417977905000775713905228960223795220949356347669998403584638)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [295012731672674566862411264,32911838036754411623937,309522645467177110828193285,303472260534549017392715271,259945322155253498645157384,36455018197933184128523,6277841117842580806899276605085684769138086330443893216781,4129898543899848922490707777038,297428959638095568348845589,2535592586705766480249178592791,34978918342278345528858,309522645467170511610943003,25962752060549764262578405214033437,309522645683378491520423455,3109856503562993133419739551264,27156489905753658496547,35420775183421598570021,2535609509748473419229479867943,37192905966481298560555,231609579934498555019755888675933097196283216224064813794599470502980523300398,259947093583189105867265584,276876482852898333780481585,3836152894397205858900489783390719197829010994,25475944474770040373656479777920568,231610021646307533337053011085664764568983100858328100377096164832121690953274,19311171596153290128352630305920573,2991065034675804242282220557886,4209143638755366494642367698498,2535573241236033231802486789699,229723062631075845329589828,28272909954657348149324131011943764947634637091037397282826906886510909003,34093618750726335108685,51426725808362462321921194682756430372384535700673808618133070,3451282953047575101481548774675534342734360369727157024973068256581201,3451282953047182782623087107127802581587903153729814777383306957067862,696981373615975756849193685345395262068316,3423140386208716384,28272909956299839011161560227069036079777248130744659492293277820611106408,421295371660634724751459152805694049903343283572091247786330592873,73112570400034631188710815706995168875,421299188530856596839076014207768644192567723480217869461963052653,222466703393909317098968688,5709671416650001251754816520731342320740636275,2535609513438380730910772794996,28272909954657347879610902130253833254918522605657786861177332081892955767,309521760167585557207357048,3451282953649784549220208460456038366215839129675640900051854270305915,35273525729731649312380,299849025120701885950760574,2357317124706043034587751716479,290175846811662643952752258,270826097397773511752160900,631635859755516942799583184777927449515655,36749337333015270102664,421300192450265540038943921568841154776910099036493275158118045321,25962752060549764298615998326019723,4199247365354344507983027771020,421287737822105284764198040511056660311251394734366848038714381966,217632328424945755207800464,2416735833167915194939288622738,2535609513438380717724418381459,309521760131583148199024278,231611678348552994231629620959056197340738082323017131747223084059434679703192,24015403015424706445376282373133977,309521760131563356989200028,36306507388855183971998,309521760131563365848553119,2436557382677474330519436203680,25962128096456822802563099775243937,2535592584787124941598610724515,2535592584787088910602568504996,275661651120449283133970085,421299188604293654296368522513379081334105322981295681520828585646,2466271568626570575564973414063,302264220284781517201020592,28272909954657347756912483637976111939441921008209946655818659074957285043,421299188604392429519419807427988398083780642869441843379616257717,2941424122671004531685369845433,421299188334640289618137577775978028693414794128676949026974111419,3451282946819954582118345785620705581087786637658250971924658799417023,281713809660803582755346114,2228552016921805903403476588228,28272990841078564189872703823966333344401681210088619635862153996082255558,170161387176995477069626962895728023242,1897368295681047502979234705975328608205601579788314686391855302171831987110057678,257528356446190115056555731,16414045439516299805913073099222574590314288856,357850307612056555664676570,37783490022612004640477,67797524626382444011397843746247808735,421299991999890700417128437276423657692449193174174350503214225121,25962752021863400147132925269546722,25962128094038823589387852846208740,247858867972308196580267750,309522350535486509255923455,478752777568851908727478019,17850273567760401094982950271293195,6277862073949183085383494998300325643826913970536152733454,217629079942488143663765263,2535602259293131190783443769104,15543196623104787459696941991245075822625868016653584786194095977705515076038549739284,13630789516704225927292148277974806,3644650234838800546445638768408,2535602256193681843239114413850,231610683930847766144063096287441273802777878869943829146202739666228178491165,243021246520722781740603170,8337122985604165219345747296945047621543321147994722670371,28189921856644709291812,1822468997523502718130885728039,162184396411408589521477366148541585193,299847400960540079474612012,20284826335851861729320266833139547,127330048876500831963526042148203327698948031036153900419283619537567146375481565505165193,37634654943364911503242,299849023337181875510744971,2456294298081114071727510853517,164839119993900945208047812320952162190,28272788546029050779289984672288394912682418965541537286144416840737527705,37192960029470452225948,35422018535405181605790,3451282950636775716234601649202480010273442936044245753974578109388704,2297888753102746234897924626337,37192671700111676970916,304682366134969280585013158,304682366351142062699190184,304685908918776304997504937,421295974385000973180476432185691186744309815595344132774410229674,766317930942214463312811629166734963811242678894892971,51427731248169063127695750697039340536234339593592827635210157,35421856179289668884398,37783417916627104864175,37783417958408547637168,421300393734395782873120318048577860534492900829145056804538324914,3763492480381030368143943833523,276876482798848542256011188,295004614078322860752017333,276871021877967608932833206,2535609513881102575493447620535,309522645521233511772428216,421299188310117367808930107806890461817982270767473236052442257337,259946208121428378947196860,279289021235282238562310077,291384329711228145885452224,421299188530796725693618103410492433727626793208571669646880970693,3525804362961725590651708676038,3451258266662271636433992953739306140855011708299458213748615704647623,28272909938199289199453216777634817277400838831447362692182192062807316424,2990941722028486155076035450825,10385752507535460148077245159086028,4090256657200985375872209491919,83085918475211070374034408184411723728,20608176124192823071773857920718801,28272680742444085162166573208410479603221897197938059622249964887038400466,83085512698250258351621328679371315155,680641838234351290371258127511000225191894,127330231001700433194059708129460317089804136815225328784080992761115859643566227451189207,20203716508109826863525316784855000,25962752021863399948941552289355740,231611678159802094939290474170504404232503560235400096447643585366411930146782,2535602256193645803446979041247,308312981777799533271422944,85075865770822369042751486915555170273,307104351141907758932072419,231611677917108272681818749976893188271405882909494427978052752381153625151460,421295170842410073142460504277754701707284590330284428667871729637,2139382856949714265776266057703,35420775183421598504936,2535592584787124932802786138089,307104350925728376260302827,2228535090779487476296339363820,29517817271176411781101,309521759915322405422929902,430393531643407235837728752,35421207768704862427129,90623093402725015067718208779312766024109859117055]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 591694032153998339781420094940375043382128508956572166534463566023718580281656191767113014041937948128447832993566189318999205043044194104902034183851990994749943570144216405993660952464651741920003529884953852898815687437307536569319124023015771945182943842479277357666233313552755748290010076839900028229713561097474456343921459857555662853905772505613100602513217892861810520680846961306706353206515771695181858494996980004568046755450279390330998110377277324712160600599515564931215747537694368330868166619558301337117716960141277086106322374377860692954807807774001166357344234257274545429309760028787394991264691710862813419919955254335325032358423152175171618026235745656256568235217664848545462054409073173138694609943285113402962417629073666336552737580656471663074866430848822348608685970381475362540715136855822474193277687192435708798098421048335341423393835778002497503493984547996471549208575689688062037436886173738819959964201308454436327001356059732020145009219363057430281819299204646567526607008981617447065826550300308734059903924586901794611888459489883851250908312239018295735901620537042296616179428359218997597122194388287106962110528469956097879211672742615139724817786317665792998168254407625603280318576859985409951695626937756985683951269127042663810309725940754941797701215207124211563591710299375058981820696442058216174447544113275079257067415830214777350442976838250476758900106434024408328808789890635644763895024345872544053708297569348703650814176207903880794971446958772337494636410565255976730946212173769835751351211940623690354494573618292124643546902957508553565709505663676858105314642146567238271231591324811472284784467728312231113353144842890372041773508754674761247989181679466167450203608451854979290508888009140982188841693306260888115416114147409613705858870169158745639000941868421981091433786536032591034053046319029076245477930178505899205255931439701622464158812686970984161845182483609190979391358721812294523229357881894242262118159125366487386018541982266302475821170665705060856897256561924652045998512745074963560842725315415416367202416189647384261457816148047922165374653870548357235769955823617429341103462896454944054346652028524676174187620449158710867198836313072918124916523038192081890545854382972182057058960889274288738062503296828186523302482704728931664610049430681229565079383735342441937077182018026442606475034033334398218084024882670244209673777802922369165208553790932095301641662573618267303674099524222838843416395359058166924693648109480121107087951388633144380701476652727175665156672321107543295115566387157154255498768942871622636019097492664084745001500511515301102040567518186417586194193905393102295568217402653756026656959916724651104276989802203946042085676422289984651546864373333006599373446681792024701814348140523382213020089521756917419835680791379885816370612707738111354375562430041564591226591563486389319514591478500680669349339964106974253580860014665153975107331564758602525289887372220056100919164733587884977608570558330606677398550921688844874165355927808938395075749470021778454927031841961214349718833387138491455938807926705279784653784191635156705392133722884402809337719656769297311081428643957910182591025100145402475129932604492418868823192934681397128123991487062293542042145639356288000282217418304384462400683534539051993584418480916930822810847643252053027395702913840631708517374082878538982761608570021211093931647751126645979700318312365702771874992022399957445454619888146725044312806246121523428170025526645761691795816323648189335979318704064544570363558242726822992482699830066782145734)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [296213834703536110908839939,31288920899224704030726,253901135869125508853241866,309522645611314299606603787,680641838234351290371258073467804696745996,37340209683300512241678,2535609513438380704520614156303,231612340781377869016019861569253980493833891471120841359424629423602077702160,285340734711847580704872465,308308849382854663074551833,30830500677841897104142951433803802,309522645611292308568741915,3763492480381246611295070230556,3763488851832612105955277445149,2436525943521749829174854391838,2387025266911683102404143880223,276871169560024181851691040,309522645737445878182713378,28272909938199691007524067486766367969124581425312834056630115625829046307,160191284663678515975019082395018631205,17201464286141474253042658635290662,163513705120849009428325977458597369895,3179155757435102593695609919531,290175847027835426066929711,307095495515865848395831346,270825949751560991858006070,23319422911065019684920,35420883496316345817146,163512407106055497606972960848680130619,291385954105731089848113215,2416716485041508486718147172416,2832519253416520878227651762242,309522645665377289028507715,2535609513290770771524779251780,24339961183164980852353369560455238,3451282953449383172332257906226234042169615858197528434239535261849673,309521760077484977357625418,2535609513438380717723344640082,3451282953047354520907290861538931997611454525543394167555955872929876,25962128096456822802563097896196183,696981374102783361971730724138983559174233,1822452069906255648387078723676,28272909954654937472508595780601476041662237103305168185195593694463826014,46773628196183519885818675544359590358475860645988,51428123561032079569665646334672857878992706575776968215009423,279289021235262444668557457,2436547711122496689609221281938,299847992103141523242326163,3842681952546502449131768649883,231611677620545568334022525943728579511346784792540552047434138279852522248351,20771713132875189750676890151983264,309521760167611957567559842,3451282952444777274239554113251095397995054796960864086223191463598243,309522645521213707139389604,3763492480380958365525756188837,421299188530733868334805922646392872851075467135520830555512281257,2535602259293131190792571590826,162184639830051325739460424228714715375,1897358344025180857636861336166710081741166134608981671124930272790051646244034802,3451282950837446812338110242905973371649156284995957450600704166500662,2991152077334816495582800189754,2387020430027470696815352224059,1897311299071392566297159267879075514085877451303722004248731814178517160286099773,421299991828203307527619779449838310633128815648043133790215117119,86176733504,299838398426915574646610242,301050571432061099081242948,3451282942601202750564597013929945799214275423059574480365557212682565,301049538324314381729175878,295011698492852656839760199,29856974723800339592247008747100489,29856974723799454220641849069541707,9024387428850178427128082408408835087739501991895963277652,3119687488328099291270843734357,24015403058946036005546125238114648,1812555803146926324958976579929,2466271568626570575566047320410,1611772690796739544946032941668494523767133,2198841455831238706829390715231,231607591786706621609861845343743171645909792162476112673772004435824033798498,25962128094038823589385652212341091,3525783811222792113366019250532,2436495720228649482054496196968,231605383187425850378071199698116323609483083153717652463283534811039730375017,646734717753042337028198779633348053969550927440207114447930661226,640152699523757512859578902903118651949619983977672794994536225131,666480772440896809534058409824036260029343757827810072808113969516,671417286112860427660523317371712043814699603721414102039439776109,651671231425005955154663687181023837754906773333811143679256467822,659898754211611985365438533093810590279820452661979042995999512943,640152699523757512859578902903122384220027622274376084635816204656,646734717753042337028198779633351786239958565736910404089210640753,653316735982327161196818656363577455989481870902741433901325097330,231605383187425850378071199699578003652778232772898039413491806631708271450483,231605383187425850378071199699578538936003859557154421324056328112342323894644,79549710867310297260090782126833351494711582965389842338716021,231605383187425850378071199698116279035219264103699374175644086085806205311350,302264220284781502168406391,295009779797226828402891129,165508845783010271029999256279255357819,2208736510122649265711853345149,308303093241988962637879678,2109703727635435256167126374784,164842446616102005132628977885848902019,2139382853850607218198875576709,2228553225847157128277437028742,696973396706349789276969820066295390443913,2466273990020326920764349258122,19960198792695831695346800077248907,309522645683327902709422476,2535609513881012426525422098829,309522645737393088470423950,302264220284781517737892239,2535592584787124941610959247760,3451292827882920487938396598249208238693187772129632023655746089949586,27156904261108635736468,309522350427382523064326550,421300393930582136983109392666567215682764615343448903126384810395,485475271135564144897011799742727704481242812608116287839766976924,421294166408073654956976138097085630491879967714578297959692540317,304685909207077049893394846,31436566948994058131874,696981374102753636903678039636835883293092,3451292827078961166011047382656205976453322719614652908823784568822182,290176585582277488735951271,309521760167576760308505000,374784271350003903954622889,696981374102753636903678039636835883817387,696981374102595161235836397127579852609964,1897311299071392566297159390580496296815840292205640247583605742484915259104106927,297428959638095574791592368,231611678348501975554681636148985311492404461079711240206057087942576989182388,37635645818847963879866,304685907207250112625547709,33059303885337755949504,3763492480381408787072150280641,257527913670236370182445506,79750578122842671044533527388132013670591048802292881034451396,696967412583883564673603673563082477541829,231605383200915701962421927852003604039284541901814701365299727953523935451602,3451292827078053820893972788469314781844251294819369280094524310723031,421300393930525267031397578022048045320324892177380040738633849307,217631442692999842339887580,304674101705382887438457310,1604554069186609381551642024415,85080734143402544896157597950016788960,3525793483219698919139366246882,1897362863067509295792513595993880267782795140814197516201210853182748107914779107,28272734691963934196767590271812960425592947810680906513504578626846628327,1897311299181901430476160432963613524423645226492678575055509800965538422271154664,421300191665526044506335927124494233773711453433094426467686062569,307091953344616543834380779,275659882034579010687375853,1372184007727142952826290447714084516927984,297422908529473087269968369,31436548934595548846579,1897355626061918475329242221965403546053935980315909264236055321321381238450592245,1897360154601413892024652516043551258168417875134501821499891188715525910866336247,6228816243121226863909629223116287410403103902066188360190,252571494020927305273223483840311990783]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 2567380769521650268447884473393147551936646369224556955817726801062443430608489362270484250610898836213594839273786508892762653874397120997237012015421114543066329390253143990121261004768617539980045831390597261758729760993266217895363795633757347467553663329569481356629258195837323074391375165024089628270444166416370401860145992735050699107283655210631877750649940064919120940117303769384749466893469878798933818639046828830515084957940497871518340992139637679257917760459938988082999266818375949484713746911361284281787463480110906612763984454528328661183666758441437012921349163492455929953586563521735989567900608982056877532404372103801096290344612848862804678585838347811700195437305554001611067988320226909383614518525767387206052994130783513601857245546942333318397488487164891689199862720880812717842884431367126278990062300547363585643351804982640869146163389120963787290305966591255011026850144430169430956954589363070312018505037285777102072888875314305408169467112672138383186249492865889948044904132231768845746575177989359062933356690194169204983602091169276590119820826668452037225519738740925086074374771669595209330510253869236449633961312716048835295969934935243054043713489653767332112843001494842422214313053749195498599692575263930721590559971813130496606116889742027298983714258173370924933539748275995234714998484920820365404226161275772350886627182177466815915024924335654565181954586350377719341805973027299617627462030380220017684160169066762461958366362052468158720859478352754501626504431548476833669956738094569308226674638806754420222852444687140459926168976954585481535831037601797926200000861158963142566472957864902501423634730347817047816365570552419468063293620239868050708751263588057949229343322049813963988531110024066747038420589709636213221461109032738683056517175248652983870793982591826128789978799629557486205779638669638839335763107301794541082664180023398682633799501775543943946249605053152139841162973575404145119132756708023411320476211513961142978521701118193045510365189742978184233994742185581781324492379611170319755590844683169881296499070537184993432698787604201648705913017519803957107386071890317177983807922726509579275216469546498045319105401206589629546039786632673799971488661684139475961603875090531957537887217294089296872110266312665886724585641024697625739973733501435382452480817025963108199572283043699772679185335437405523657496533468358912049923243508082961077522655772283008106522732068246317074874025547791001673315635092266174593568350292029793651027612201598118924394919894564205321057476748302209173840122505257869173701598271330594971020219588840718907756543831360822349675467283591814677446640570814693012964109796146253265331671975074952813020486570211810097743948834795565798312904349411825030588465965354203586593407856422615459550097645463310376808927269130287824717544995085330264716853820205471904376887992819449034564543108050340652308723902140891590104534135770688466351489132348794609198124148833900641762558370773316757251908059655550051218488222245242211406233069195104348931198074184253442127471069307171484640193451906013058878865561085585342088353364633362764868752311475122910787727027005029358700289579286166697968672805569042746929015926601148171760164851872899605725900666623587194068174410199543451182332669191576995663657995474856942522555681391964122472839356027571427660464203895516625048009771492428607372703014241832078441504785806839629395352252403726293113530914517581541477394069932891899732520077256)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [252571494337902819915676777259990653440,6277838121764090441392714130506351541345913833475905329667,4107749086650341893,291384330431837069465754118,3451282942601202750564597147745308685001242907253262716292998733666828,33650104057087244507661,33945143970446965905934,309521760167611957566511631,24015472387221949565587707439225360,6277838121764090446854513750127754929692574593270880311829,31436548886215157979676,252573441568105699873661650736127023646,22716853391916786698027702912457247,3451292826476653638557772324617487981032008020977029971320120425224741,696981373615767788967370575634326090684968,257528356446190115055901226,297423793973223808626891311,20122586822542685313593388487678513,297422760919513692418054707,37783526016212301486645,6277847101230194836635031555817926684516548877903262554678,89162127092199145417986598714728635054750955608632,37635303532075701672507,309522645521220304209156668,31436512846421143689789,232140323704228159728261694,31731696813386354170431,309522645665370691153435200,309522645737428272843037249,33208012896797813873218,299841940490078486540360259,499298908349729660140624452,421299188604413393665440778996451659864669835219539859661305322053,259946208121448173377919558,301054999191141112865397319,421299188334649269084241973010318301098999895791254644188803144264,3451254973442881489521921080946914419548816409263970632133744304495177,28272909931616466667393856710266650907288032255288191042812493671370758730,85080490189922562566457277885816674892,83086648701388798739528118722262112845,231605383187425850378071199692269960215561212317348877471769020285463520483918,231605383187425850378071214670470739357402379419633819285108122861927863491152,257528356446190115056687697,83086648671663730686843616574586755666,83086648671663730686843616574586231380,51428123599955156684308733182954481039555648482608398112037461,421299188408250972739729538151634431126536175056813393801800751703,28272950397867553319325830991634016105054632554947145782100503419079662231,3451282946819488697487611848949394927320835328549367593178667062565529,10142324030199653918879105344379547,9168609895973645505203130618911389,1372144794933211265215581230972400031111838,2466237717670549623838492695200,81853548186593037870064481060550849173017295067809,3451282953047575200256771781288189127266279055986337034141818206722725,309522645665370678268041896,3763488853160777663870545042089,231610794197013179141882278174721340916571571220722147757633479424626107259563,307102578254871850925464236,28272909865789052932628177740009196781725431305283192926672599848559483567,301056327572893806116510384,3525783811222792113367361428145,36602447800010035337908,301058835699517911549024949,1897362869031346125454300412446055954295204382116442328612761557480159977493928631,2476177510334555939558418127544,270824178756111697895529146,309522645665335493895428795,3451292827078053820894338788353959574691302838642070930584644342946492,51428270743460265113323529417622082596846934041376727900789440,3451282948226074410702269985163389878991172724759054391136512405576385,1897311299071392566297159267959900940473434555067987649746834527263896241998863042,302264958190575463235918531,696981374102704114470388257062384223165126,37192960000873484819144,3109852884902137712962876283593,3654553748068741149434301127370,217632033277260507711707851,28272869425869253221067538202716265412715387683505129073170576606223571662,295011107998866309462497999,421298986461992850263227857239351426685211918851941418865951939280,309521759861312194974882514,231612009672810979164592604086899014404540727991321199911879478155588591327961,3451282952443771849399095583029569245471520432197158097636121164290781,3451282952443771852394077857974968590627547982035749570714030271011551,231611678159808681175805702920513465613423519404839777512811967459618601736928,5983413398264979572278101462190435237935450812537210575592,2535573241235889101223127456489,1897362868810328454695989291472011435448353588943920557987032916608842297307994866,295005056854223827994548980,167502200929530090801243688399400016629,276875449258699078823484150,259947093583189105867463415,24339961226686310358480019850042106,232139438260512621669587756,28272788620077358583119477156964579261068401254110794060556093690605902658,28272141502371319626229394494398823714266962440943745649531573110992673659,2268128621035718097731423148924,1812563058030099669030655335295,28272748106109050102370149978983537009825389106713420034079811603663330225,1901679023789758189140256267197,1897362868479111995360511678160068659970767306826130592400095682537860185277766610,1897362868036793625428788408112726025816889663844775625367508374489409646335794175]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 14053177248674572670441014309323130646643082796029147803776589132669166233976806998179662656754052235873000466727965232239617413608275039357309436770723705675872165863158042105946729113760686328824092051058293410423772327104547265434910748310166436756527123261285766331574072870731858072978889461731362278084766131211541376868508470735062318773739072356754599888365743079877910306772563917372534036790958222022918326440259330102264645405720396213716703625949383542104369848299927857290191497363592012345871396557510584709876259033094658252108642308200501685308612569979944795119061159993912559660615328679608524557745347490033641240358818696634429287494419694894746532937755903891233317516386834364726288321652573038683246781495540534353738184237282382470652274388504588239555740844411562776538796745614652097757352937649775770117501981022886968444213610287518790154010800187667568001137492119329697048480813866116599288014200944912363523169705917930608811369516985200717119339221932279090701218954899256890148270164482593073464181586646268429903509415516719479226936934920619853428424516127464594091261363762424341288479588577703177569494656105409312299462329582954142488619628576037269828725762044851647611040940772730354929933297039549065131475540306026830350445842691933281595880436435313087751331408183416231089678853387498907942177800948469904583283470360453011001296875060739445726068011211071697671160813216720799759158312258704473017252707904439732254043590468172088100768287904015182856858359880110026185442746971013714480130983092376601961300458100039869715751375266095868025600435152103570109334603605664331557312176647048932927032068282898231582447445546509636404370340298210495492663487879948264375141271861159549199499788818286574411945705959156212477383279922563509315029931864837710460408893364253091436820405977309901319331362059658662768878225989958352681743123311818246251428540134718540076956285950070926420005001032013832230399400283110064662515344707035307110301419893670996367594142444614273938220802480146815058414783460629009920256106353930083333875527883609538567947989284457203128672655846315564884464951837686352501492574016032495931012060009658117751327050315812040637255621623286578031286006681010132436896310957705464086229277711845119903010505855555948589078383402660398018681729728320442578923053960561900751022073093324053814136635829638167302903136850808059256157912491138474737382810777995030532233696181058688896702827715437571151337680279987337627509131602700101762234345561052401715714799297183862688539596654943107661834824977810510827504590629386239079901436152512442664106956008860004019145312354648939609373949769776600844558383945565219641277284691191834827914499475525670989110424764585159448091632330261346266249072929859138522372915935772631698307976817589557655375769997815396583812032370089765690121541009069231628940022050722875088080914223846622352984770654966762519442292853253631983113903161361627502175373321837443012081210561399584139029936667056087467007525411997369199140730876156621538725070824327408937464839164376372329522283310941060387179476076497701294981810630207303391773653048239063162303753807745267464084155343239333730193329577086199711381779028091598507349779290821707299029181)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [299847400960540079474613258,309521760131525973862292621,3451282953047280862337702524014729540105147510363902227061609004965006,2416680216823981986503558208655,231611678119344078606719925137880618445155713136809319841016605040012957228180,307102579389785554361949347,2416681425749801598933709659303,2109692848188682590625582423210,3525891407391751382429267532971,1897367389730012782310890818716946266399814630678901329170800513797378231139474604,1897362867374522540487349239812867224768128054572538392191708734667534523388304557,232135009168210984311364782,2139382855178826843498389609648,2069125490060475883376072430736828223790303,28272141502371319626229394493863703842122825527159743841307870683908414689,301049538378344382580563178,2525695110135119783458046680299,24340010752750362510993420037791038,35421207755485221395777,307095495407766263199210818,1897311299071392566297159390580493008437118184719751148399908360222446799688965447,290170533933161450995228101,51426725808363558581937330495893954838780397579598868086431197,29856974723800339592255804840254946,421299187329248383733763003294857275087775398206413091743146089967,221259253295808386007866871,421299187329248383733762948848349015223282669766845312443931336185,28272990839423416900772410030902023414499091275592172274876897581128392191]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1074748011938851210480251176152966269654281252310202944201738566802231768054794289625074545660862892817761656422129936756001978701064271669761413385428881772672483774607057939913605809234812916797769635044009939738230053260727963938568657610734629655839450834759851043339891756432226165284285490903476539510455578920066439627713389272638706515803725292738789470852372598017459039048229993200130332431746264939070497740860762053830446282273365381258730956461702441137044845588311347262736743334946317103600759959306284194819362550501776963136863321778782320118965096589639052182884908676231536402484449470469019546117862625178679018889577589467022039985298764093429657598647720772023804541326692392199590878462683064204399614621302809316689726646495987983524010152227573121052108873223083396940834060637159512653254655745018368367475076022241154356071662443657732037896365734155649338389313067902406236924619724323761093381270253408306871989071742163361834404894412748547318800982081007260894289140146506117420208757968071481262161129836731413402415611196530683010787750919453850751742536806087772318067290000811109498008324950728444432212608574352207585443353616388835474137171601515584988675912081789424338644963663573035411529445772095760267667416041092381045340787503191602585342042713333821627079591183014550081808535115606797842036289526330348655514862653935252818975120071691995300448001185895585451796244923897458717599663193784306879535870550095700214326100931518700144250318303399406063241350302975689774093504421486337292821049398278337568330423944482367507360068832000731285757361525225044294507787570601542438283109824372336601657971814120248871623333178719763320784868483363621900895856117989435793341256811757745477912203278976584372584997089716844747594412370003433654806934703132547495958596452274114647470373406187664732255726185838257146788959054185751425505314362046741875876471586401277375200842216690642356396783860578651923765229377465267535127524866635551374673163130718649549262269488148362835658040637640427992785087859552142256549289983870943202994487361524379497807395465149215520988919327913897842245682220647874003677144928962701986590179276857092306926954794086458197583644095236220314596047792439963141439819051523577068039145034040794412965581259509943836504055419591147834800383469475943083120743056988916792070075007779565968257687942727716639852381214855520862802329043963452489758661986801635019266284977702517427032360204825393476480953685799329079140257042329953446254417124892119661814194728891715495614290487510575349387027000183540932335884379815337646568944468712590166862212228921380429736224675991634082861922015895442702502087181621716498958014827650769943141048153625739012921379426625589319143104336118339262295272103298220909237972638691310253930113807507864264656271647724347758028601049172013253673181122031777622114053920852410821749936591928178780134030421523817103978150155099092159872915869403043753869542068499859002086622668810324)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [24795162366590891302402,5442013464301227563433993512403014267075599883,1306838495002627783661404677102453683691025,6277676490278754709709146789049548980547257004091520753178,309522350517465499452087835,231612230191615749262674943731428264258036442477145148430530187339021789077021,252572792570507286845427869371210309150,299849024472097779045113375,307104350853815922052767265,31288920815652421901858,291384920277302867188096549,5709671416650001182430174320750046927195119144,309522350535468910897962538,19797929608717460338546900405558830,12282968514462652865770277279203518773826090174041731754544883763365957671655889053856665692216880,2535607095586795555852462759475,19798008898543603658876574001176117,1897362868810072300646452932279393263804742569840636912205305596786339276515614262,2981110748332759654290761326135,92966700533737510541086351866409535096093896633044156798377863926092621869616138746035592361305841208,5575817935492167824233863174035097044728979001,28272977364386596997407150260513677951939898873814190000825578804483628603,232139436386788674066751036,3763492480381246631096749006397,301049243176385011509763647,297423793973223811311672897,276877220794718876200476226,297423793991242609478180419,2436495720228595432262971629129,270822702007711314342682190,308309292104712417071177296,379619974628471217819819606,388082455365773622042762839,165507466282002041278224415580807241308,213349856354515998466567698872810675811,8544987156377316095464321410413253917658997422017417956926734073679539074806476265823455875079793,1742394607749188349428592042652660005347015,421300392532781577976469725111274804013593912704828513549911760648,19472905956179158684737846124125963,3451292825471924943262218772817650912014025622267441750124530972925792,231611126141420700544694395463987477451476357461705979231755316306542314561378,162182854522389861632372329899052605289,85080734143383199721626390246577938286,14273391711081279197699437545544275481420668808,502907834370965731076561290684706159448750644794269579,3451292825471115776636079263696007782163197795344041047259646990393301,28272990826265607400693031439353310780695812606970305749824970351944572919,51428270572849313584015412775052575824026541079185159198515193,696967412583883564673160951705313448304634,28272707715560011957597869327294249920967938604573811439605676346898292732,308310325320554328553398270,90623271351307884833116860143310592499992083603455]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 68389294067648082988320735537820001455167951645054279180248108113821513907769910739723241739811455646775223274557852897347050481714550310164103300600607667311847391246827356342751449220703258503491636484970460543207675371373960525729702748854917832109025533121644263895510094583006912740753161001494240287611493533139632038617528205207365807177187152371831186812358098241818288433107033254686631186682004344944956764365992878473204258380622782910819448766088796150732282996003161484831774778104667330490497854273662475130329220226979744608663044657683846006634169641403051950986562681443321986271916746749742358768953382925617222158322429463203089178388244470108382975724666246693104921763946648563556278309158175312251610142360386735699334605344627787346173745081996803309070343364077264517902511508292318776360267246944795372224789597775591763355703596142249441738023862351219474410256519162687528410806983972769938134938210506151416327513250619875967841134159551606268008631688331726864098746324259443611349456780396755919806127354713144075768071993724322606910838267665316596400150454220288357492174737377835615120289063567009662689082906078184328255642240616526620255003990793057682118844285633916056376990245952724349059889382728317098674748040828291188974659720173911029667124346070319975095110766177619505769451107902894130363140699442757020751250397494794771120594629666979748190152548075326090411653890727728831021009260043203567563356864808245987006271242527848379932505682462598430672750026843472499521713247005811761512128307498749934908558103719980936962116997588787120389462396118265779439960139582694718093913642613792772782563707695112893730170703142667294617346080757502798550331700872494172669976848720390961159108623755020171291531051899040998460557529411522798075157899760841451687916870008892787347643428676757538954487121172260176749222544974309718315688171215375462438592666477125685603407661470393086423495239392269334229487476404644755998968485724479092343994871843048718518643542424161953031378699988910140099979363683255436137915703864241116595556088534456505264547591278419341083571210842573105080849941335691236811324753815113583200165353096837370123879880619184389872638383060647101176851754305347719994506809520423391840836083769799242343011092313586798162806112914782817916368653623155835121602851439454440642682637874071872404294664153410772666081029419424864201274343701145274444784411255280781658121892724703665562329211674661329718006886995321490757819664285486446853540277102770726668174700838204218745988159565510459260482082296210799442130492787199771677697957759008324678031373191204626937489040636511796862054303790658899843089865631505274929820362329116966992464317597086111057679328008714705535736967185793205620239033693211419997639747170055729531273080772532110539281425870313467075350800281074411279568503080709045004504195292563052752150145017776117323047898649020655087893468750337954469682913622033175578300520469729378177532644484160960530868866760)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [421300393734267062577646394494141574961152482975742458298673569871,28272909954654937055606951671910554984188644369765290844530649100709175380,355440572648317116497338455,324005844538749804855042136,51428270572849313584015412775052575828870508498988697776463961,3525789855851890149130914537563,232137076788919857973076063,51428270572849313584015412775052575824025950765345006941380711,421300392532781577976469725111274966312484823175324073924694024415,421300393341948204115978846754404736010673331969345243019671413011,421300392532781577976469725111274803746191602400127341374773567935,270822702007711306288505281,3451292826877186565362695754795224612880278417752031275459723950203389,838165351076475378097771992921677431272865735578886655]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 10675115601776464161459325517633534850831720298588239600158559979642877574630993535968551420939817985986445041965621267943016109957062104437024872451061739347719840354770525233546284229608324401193773439533840676108061443819344719608548646748909090628963388932689396686533001847174938130134011674616633659102622067652630522026738284486995949055467049075140030252643134870311400177404877027012334142080156678684382587110878397159497807411713651140286583040770730901737048454637225273754465722985691505564929097189454147713917039312955298520923837966872556698294628645362428954282223434040434023986681591931695856337707796012699027997233235511540524841826124545491543389657493513856582873781289738114877115487501114996569991508545920465411887179414853999576795684185363205207566456973843830547667818430382927675602466436395417867405592523801683414132709709594898176612091234502570887394825587444825957850801206182814568092713925747946249146988114036161540452792999960726172128995465310533218011573957896463465709268981915821617833539685742053046377549350121831777037191923039307956649557585614603607102281235096292943102859115698277769427778164170083409326360813425223296763818763768570708874340676683694062472876316253916652889431268727851558037584839836971790200183069914344985065240248131455359187071604498049869057489747893113486538345994828314377566512609075716050294244593016454325682408848809751456580804294430561718065172225071510559388663313545276522915460984963059633371102673860648238130306402467742034035635356554403718716994223486263519409748089505185664356664945552547482805740190946319094959532254542762574371683564343057397128462831061449081918218231678107765232954041146010901391168491692975097133719646748131657196579424101029024448232512391193233578742321725798053763189127159820255817296919676805369032773806881869790366333963418408074776751239958686854086916002067448124568719190571242976573447003355252256667626061667405776071793116595952838070581520621438216925826600549528229553714060815720890893412553589685977727827910074185182194108990563217480640576547388327448622940924071284073169612864063512755448593810991674581314713937726186419255766523891767766720284325643007782916762257848903477472485316884763564743696061426018424244390064836518119632596362401422516910058716683754697509253946927146025980532384885353525923406419259032375364299109620507096517954309618646923911416042388521611863695242893265096481045818655659583480046603077763243819504298257244789073061824590989352591244312071768236835614262451762174083816767573257248803393447755960309606420077297192140014601503465777441770131019317816142273957852987395247189156102963989789397043152488683579876072754369075639713228227063889566688659140209027669831661624133914481690771899341849185482402434791976959565721374109)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [51428270572849313717830776991122412566673779517799499660960417,33945342142024709743267,28272869493342975448040230625622909739202593853482577349998036122793845412,598938176717083698697919056325898242925222,2258274672583627942038856704679,2535592584787088871020418605736,279289906697023172663288490,3109856503562993133414639051436,37635411631660360901294,23204007592447390921342438517285553,2535607091896960308352077570738,2535607091896852204368834634419,37783417923224175551158,1897362865828234794455406261607579472094914693356392931720889142897593445990703800,257528208872182545231225530,28272977318312469392413381080977400349876480828507994846480359215951422140,11330118039871142568258698216624791912475992765,92816461081100220736602829895634927973297193427646,309522645665315703492354751,85080734143383199721572292067951682240,28272909951364128293292588571866549719099163713612643781963896504720990914,680636520592132038016979820284234238829252,10571250205477618152391873309860064771913851589,276871021986040802896421576,308312390509119293929661130,25962722369331634563323470496048015,308312242935166704253445008,6277847101230150202476196094747427862453369468172511912930,290177175950145438522713059,290170534095339431124181988,275659882268902548737270757,232139881090491989481661414,304677644146914154834732007,231605383187430792115051942911740255459683902061646998561047881545646115791848,646734717753042338125484815165895379586723895009251754968722056169,640152699523757513956864938435665977566792951546717435515327620074,666480772440896810631344445356583585646516725396854713328905364459,653316735982327162294104691896124781606654838471786074422116492268,231605383187430792115051942911740433887423562114090746166876764391327349744621,35273525729731376751598,231605383187430792115051942911740433952765752742360308713496706349515903771631,35422018535405177447408,3451287890364691567300516478389260859991967450249937315073975428883441,79750578122842671178479576647476169629718608211901145629729778,34978377824552023925747,1306838495002627783660961901197088123167732,28272141502371922865606926624968227563261921894439711975771024169977914357,1897311299071433049006505516332980192747393678659943942270791698723750834882388982,217631442927400352914777079,594078571918763744776525801324060163427276347308977199341566567416,85080734083981418435018296131501597695]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 37052217607363564897809319970524445047208519193246321502493808952339703294385522538276985691120155895514676191955957105040135900787351955033413702818225880651197834049482821266275030505593736059598184163333072380057551109289361663828914630202017661047989146950943767746500902958824125936757587297302015236376829087176077821348523221013611957298695490520352862532783635150202740591738202379481770302585692996711996755318454457880320814369619422916778497443387233624905049059984773489053001555496034971558116509351358130199902330846479277935723960805214670882592502042735961623158885720323986819325499642087113691644162536222916299405574990528835557459083719616918745875234692073365429773171752196824125476191712297005182067546512885469963592802300320268757430270022934770317327270543696884187182099038669529989323502491891674578144953212971579201751856072678736801142123620738391654570487309544360685954210262229657484914310161390677200251829100813155539435701088669295013789994825229621121968351627209618442885777016489341078073900575859950880703693731674197605918207133659519895244001529795321615852400076263741667875627951110921060110930700003946459618588939510414932109317163160252440754141642441358354622008507507578938066477708069242236193996747121847013204716334655455054553667053037725949134254599305744738006071113117262044559579875103824742773202701394939902268860919507753167153356703266517096239480000221588143995529729650495187675548091535917244315442861964011811147191005609626474473367016177917917035077841121684966087763180790730033014726323614688290274244300357257866669940611439154178287228403499516651245726097817319692353806494752324615057004646002495090496458510567600897351390139213667633610185141747844984456361755447091746144214689852923476788759639484430167978543463678899156288112336280912546939131822120979921768407423449262930820042000182020651339873668209801735942290118254168965158914825321213966232188762105305118662398799039490706235567075431390067909839130502407141195206410967940282523796509232909808442569581208156815196138109341945114520414453443555420992892170796585319772192708877300413294973757721427421609058306931932697861183585981106954317933153766781154239213080208332041387849075983468881390726090386171836539692231650768274938869820571235901217938675096543566517659804995305839851490995017337194710156816720639915428039750998430820640654926435614458150130374401770476222574089358029649900601729569198942186153108937499107985790770887448531446551359326784052251271106775754664042810692170727279206170230257930709491423779781031157778655278538597106488732622860302537089740748324712693947560450904634535043015586005042817630925217382733908022661245417251600544972934308416087292951897866433828557209258368503548590525620019636603650150762552211316877413335544245373966891804978129955846251609679714365023502360576621805935301745613013699096491127367602431662982790784401466985480681275214156083752834369009617595417226026039468829004987083116821043126863264)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [25962722349988821413458407658071093,696969406425897053925368457537443566363870,24339485793635942417332294083847392,3109777922941762106782305297633,51428246052920659863609043256109605056182664215280545858757859,3119760032732722245079463240932,28272141502371922865606926624968292902792958179210702008584076363366016229,81960117933698782673403725265101567848473777283761425970799847,79549710867310297260090782126589823944690472793087236717847784,80554047144972166182304508434303050571266849664201482239911145,78947109100713175906762546341961887968744646670418689404609771,28272141502371922865606926624968314683523221629395853837093349273112814828,28272141502371922865606926624968314691499725676555236430101801311734768877,9710658064857214021007175552591961852086348892198407677166,28272141502371319626229394493685265202793450966686537192136866916330513647,28272141502371319626229396322078947675464157465733693339643499035939644656,3451189148238760115430533035274441841056078590640646797837645016868081,231605383187430792115051942911740746184984579914543938265477178024240042386674,25962752079892577412450065121813748,25680894312502955255030,28337333772007582901496,287758586387105632583099641,307104351142046298204480763,51428246052920659863609043256109337653871769200268218462905596,3109777922941762106782305395965,28272141502371319626229394494577425701098350798907611688697192362458096894,24339961217017412576773608484185343,2535607095586705483859915351302,79549710867310297260090782126589893292304329382396840858002696,256320168063874101302404362,83085188219282875150287780710198846739,28272411106775710719372716641027329412420338576071371353881858514959639882,680645826161727554313344698854611398042956,24340129601038763005572956227249485,2099763938070932324591596905806,295012731564574978445976911,77103905656923706592079835640368342355,307095052487692935423993172,4169501750285561473739338229078,28272141502371922865606926624968314674217327574774825191623389517659120984,421299188138415009873272190282834019765615896139697212926180369754,2535592586705766480248910161243,37488323863312148047196,309522645665364093011076445,73724560456871457511251169541853109510547486940624612689880414,2436557382677474330521583986015,2139382857244862179753859851616,51428123599943099161963609616612017622283636441396643867567467,19797889998264751588655474400470380,24339961177118580614623372737946989,26043643975789873487771007501739375,309521760167592153471821169,1897368297558592141688053077021752936116945549631255402644938866386658709508367733,2535573241531181136991503689079,51427657640486404531012866335281287448326062571027030768788856,51427657640486404531012866335281148799041662608436242066875769,51427657640486404531012866335768164314016845491623756729591162,51427657640486404531012866337147368167065159080452169817040253,51428099047097775171622019243032796532280883356012808852907391,307100218206544119539344768,309522645737445873887749505,33797732176031713469826,31879811257309774587267,37634672962161467303300,302267762221753456221332869,276876482852898336198141318,301058836402119036642305415,309522350535453520957973896,276871169560024179972154761,299847400672267914899498379,3451282953047378942052317896272959464241721921440893425636575469282700,308311653486127635640919439,28272141502371319626229394494577409365548462463414529145994830924623259024,25962752021863399948954746429089169,680641837260637130753822843051913214600594,421299188334685194986829225581194300051943111853198870032598607252,3451189148238760115431265168771999973698380520865884379864035050825113,421300393930573157517049631588402974681598022980033162329764308378,28272963879486592319222466741482499323042579232477385204323622745198208417,51426725808362461519078033982041792230852435904176069528692133,83085918029501875296233543432043668903,13381971624003563297959823989270695592199366060,28272141502371320043175948723490728936234549261893071772227269445698364851,83085918386032233683047832667863655860,177062614936046037786853541633458018849502107262117771456885791292591365763987423642887608,3451282950033364783010610169749305841850146577607130155442454322914751,73112570400034631041100810131044083136,51428221532992005875468487504459413062819974523242762292602305,421300394028676817375292548047383831153071417833169483695375427010,5174360963117194438887455758878790776087782854,421297581396596030627862035813885687699172117268494883620419708360,28272802062204087340042653496685014513281935639435619117464726237626148297,34387865826016434922955,3763488853161065929439658780108,70000334519935209263919100793923546943419586295715094989070962429687181972361154263560048117875189229,3451189148238686492788310258663594037432445793981441765564609480533486,573442740387309234289964409671848137282078658788391575786391676946630538416344816641693577228105383126527]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1875279731031410442068695154429837290372656010819708393768666049707756399724238888097468036107842494500070791738745483050879490586753039156733808885599548304449746076599466121839570832183436635261776575360516964420152450214456580686179171173930005623997743878048842248394169861803180605908028634605712092694933892936257303114315189991964291320270380645528061840761427393556185220050023207053883467420301602465719008420508696988920405021707604515903580529854588413229635276306563688847524582982210235248130263307479248915854391867178101570384932064000557648729144939317269287792332912063486170870386801871729061824411485164168204791900587339568621030206385468692813291274821125977810991242830942797299847350425057495151258446654606179986118030127622067924244805910945564376309899302216045870436165247954774642132072909876931879651313825597680255097199519619828682216875451502551444845365343743312527912934355050581339181820839806235782195546308597195597334970760516129003380001714949381393625751799941178388086579331244709721025234405296517738185344505548607502011100735237448690901156975639734203312307044296526243201188548358534010341466141421147431691698743605585925691623498930559939745234829503409164611521181212263087206039447672053109593217872801325530438236760694498145844617168083076237920422966173277381866374985675047938888141289118684604897715714309421083410944021964603860612968070393338049454668990595479494378443679052215516088804813195770287618037388963412832862179394368469170614383959777368798319359837173916519666857563333341305494107071259855401737626863249565392131842084756000914631485902662492879301305999922203017914672231781897317973504477789964069219454978669478452366820387088806479325857610369636166471810244265063113323086116745618080904802260970297569195383275075278735836978602376386815397234943477385129111211512440620158981203951833459741623029198889545280221619680535045334532521319743476613864893551538133746122671585460768246592221580481183766347264566844666389120361465608245600266558433620062978713193682236953002509577508495938999984539970956652961675166874987964277205941311219095434342639364954171380118535420534611963137482253326095060608468015246062066889970831256502700582386258501234619583868039937383205254575841095612779984805384296455723539131545922099793915282612196628080679358346923066633302122419877595352421166406207255714918292718069203073709955566798825126595674881670733496383910508401498397732270492599389015522888338991045076829960853138830395693769140179370404144566345354305065931810001040098303740481330740421568981469005825698297654209569611746264361990821232922346341816521398108138274645545992453283715996896883979719799840009368113111666669532595827831512805408092010740796834287193230321339971468880245922351274054851559574025791713731081205278224440900533463190367466687259238070203365156938741132719499309341038933376672387309560745953063314081268605955268810891267132382671604255890765657923774631421006073696579276369019949664359095781555513887491062786896765876893046363362592249175672001988755943903789914267413934758595907321736892887149775649149108375220051709425889866931286574178719222874931801730339069426430531068766856388131547477776902574748663306545297088176860971640)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [309522645737417285779236512,51426725808363558581953664051128821985223382548828719603427005,51428270743460265113323525430749391626245382146913437111199422,309521759861331986184185535,73927781817140661808843170131221896592254237865013519802443456,28272963881129687278727730479994340075587336262628304064255950684624955074,309521760131561158234908358,51426725808363558582057113214635371122811946999376693178050249,51427657640486404531012868331232750759682788481250127252989644,24795018251400669210318,37192960009647294949072,309520579377813059704039122,421295169984137736258074213727828555186886493980598388777444353748,51428123617904954418597552092606840187971880178369816052541142,421287737822114271904211909571235616601508026756952414358754207447,4129915476241084129444900546268,109625200910156179237421476558472503722410695108317,2990990087325772395229620807391,3451189148238686477811205382671522988511178818749840779661110286919393,421299991999890700417128437278419609155760549900084573599698429670,4449958886924625641,309521760077504773130823402,51427755732175102862551890874285278213915046860595002328131307,157518385863181932037790797354614204142,1897366487975846574234848432683773387978463133586059369874511729133314347680311026,353934872534008014675695895894258894153460,421299992245033111888703103863241778002702448767231412706198595319,28272640300878579878891661842127072378595701526570957954163986970145367800,51428123453277390458685010373900535687565688876961979493164793,51428221658716223126782514972882242166893073148207281424738045,3451289536271081611001199457300843325004230739250401546047863146325758,421299188530856596839076014209764595784624844291807641147956176639,6277676490278620774568197074026352807395459563121189594880,421299991901787040558885520830073550245841538567491226981163771649,1897362869031346125453497090609348896403596766350810747243050716067079977361123074,309522645683363088961087235,3451282950235041280002757442618859899306535076275518164059561309677316,28272909951365736212241750232299021011188763594829298946260558160053315334,25962128094038380723412692691298055,1897362868810382410797856727009333539594400362426424180389746469586951330495637261,2535592584787124941598073857807,305886126668135461525661456,2971186667128732985179490133777,28272990839423416900772409665169742264245480605711151881439908921936881428,200722352643885458023158853704145479446,305886126668135461525661465,28272141502371319626307219457657456760520869737472682206456496178340833056,421299188261089490795652106779146091110650772633850715132090820386,28272802026002384403649739313548983379032369444289261454843269004286928677,3451189148238760115438208059992460497512385975999440413158848805119786,231611126141359809443224866506906587368888790876722493274444207751967402272556,19489294636438416135227149412091368952438174726625555945469306469609712261482137724729,231605383187430792316556881230564883974556351549635487412811983343257940043579,1272149491666300455630629935343632341795548090330326848,272037975092747905303881540,680641837828534723941344348956077952313160,515094353167345854753087280561307339188105025758565365900833335113,3451282950837741150265948420822198371444075339226576169766188406449994,15543137328507515833367586871861497621755516621710666910271862334520036555177778915161,231611126141432219679295478242109406931368996034561368039914004316538143156061,1214273717129994324114192193301657101281118,20771653708129330769009348372997985,4209129131350365186308995196771,28272909956299839182863918162860910541466514392457982548833551433558566758,421299188334685194986829225583190251723235656998112012109063038824,3451291181573496499689027384148995958349257662576355604411526420014957,3451282942601202759546987058209355562254011523038128528470003739436915,4817527259872215459177427962882503084426274680,421299188261089483122634689985165023193519705481535845143208699769,277154422952948692408208216586257213308,3451189148238686477811205382666075147002428012971403682171601391363965,2535607094258197599580035000191,28272909954657347928665737272250884843993597393537977575627429298937702272,217631441774236927832270722,1897311299071433049006505516347948527141527456281155911896173631305898679191644036,138255939232536870584416698647663912838,421299188334640289618137594118837210652397393989675075223311263624,304677643984659205938882443,35421946477810069809036,231611678348552993829870688748916218360898000007873511308277653182474689619853,275668145761621463546242958,3451251684643919731014467545360259057487043770572523788498116017563535,2535592586705766480247299549072,421297581396596030627862052156744869489794871786681292430475962257,304685909207006681149220754,421297581494720652073472207886935038501937755263000552791910819732,231610794790201124242658813844516314566846221353097257814043189770782649001881,309522645683349901532931994,3451282953449260635546347402696831767938008750923407165273850659645341,51427755753133401717286371447055669636274724433215988977543071,3451282950837643046596955658851627138324311171917057204190266355263392,3451282953649956188720785529216609117672266207159574987597099778353062,28272909944781306594985635638904349378285123298196149086701278250157909933,3451282953449015436259808860479494432413664701454028167014301283297200,421299187844175866027021534923879462878831920709109345700334184371,297423793991242603572078516,2535609510633466722034417903542,421299188261113437499979773623460858486634828931127777586807482295,28272438079887017028446432142208734204267837262154908147284315766733055928,421291956108049218277523026352487092424405795733237279134674495418,30830500685095894941901859529303995,6277676490278754709722439069066826523571366189841671169981,28272909954657347756912483638065320374059483989727858561919940900735592383,309521760131495187268282304,110354346587033774409510710776866018016647541663683,51426725808363558581953664051696897813970972132416628920330181,28272909954656544287890354142838340950417867294742125196850108467022047178,15543196617674824205586646855207337821520024839864498367620694364484329580292803110911]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 2190313536857308765718147372089532116616985074296560991456684970573482034388729949543649031409463051673257393567120190102324367911778540761960028861724042338559832159960132694619996079993955359183199762959387214134668127252542403932136245884715222044322663316365492394646817014478646783913373769565810469254080691859241968059248324077565059016693078229860695839582563443505110285859903333741724765203143243426478032730235384654339296572847403903752563626806497003893526673283408664605455604581324445624317754968000555983148922174374543955202591511517778794388649194985694548849498543084714404440467322499879202908360033254409133982680478227676407421005465117786851244233751904128566858709800543163887443641526021004638854084982375169970151626313459226808664515258383331090787267849695215657195252359326980429897651360065236498224961474364589434579995005115681102627572981920715331792600261762440027735453328540488134299511148835538416374534489803276293535700539488132470527830466316315878105450343265749462694615836535347262848404285990431735759303967469771312046787199730919865439368808036651550777552471395828670923927543125006504771390043651688667092629597548730018416429270934109725459419381510495759408698745701026788677333272922043687613301699738611243840664295880078805797844702800937424879814617581800881298192797955851032458435797101905295602208116954895521362377970754970485289009007174736664782211974630959276856459157693851189244834140529713818803290133168672036812596714168407111392306690587325930348093162246959039215950115530596082186965586486613959755085913426716737947270729611082226277951337278217819670599938210707905142466857569558404912840159579740869904342316061174631894326777363298139772315580285916024953699155026933829730291671348962896313430026150533186233399703598206853958069531172297704003463665157510143202270580274647824232624122855079774004025703687651918837394773764739706567382280383401337768626107974545817273685068242501972513046232569486904053997333134174370861140739830379925177247042031467359838924068618459880522814138481130543406768096597928960057528799422054527650694474119960186328200679466180703360669952656867172083669700318665414437940623306447793732013868297625346339749557661485527786070763802682376760411940597149107098116225602034130005260232781439058450510764423157137039775569710234846351508778833995218181719251271160608405888334376357349483846985018522198506053601172268186672929514241894672022459762766939940699699808398249446163031344715141066764958210743444023629513408221273217287058443948592186021024884322676648581566503164945922176454514597151216676818003662327457267969902611857815741576609132957150725383588146628558568996670408399896005939514274418595434768538192913368063714628520066050513368449737249282842021872551702278754620160944678982698789778187647679347005021639430566000677861212972137951649184509956917232536597720634294219197100726919119343028263840003200727987629985350322861950525173716292224429806449591489956701846342214535557169234891497222309357704603854297135811406660829951218225941358201754010255357483278331587964563319372580447449236453799990074807145015512462818564057883984675693004121878527491927434824847497228186876510013150361846903536668113403150689898224367164274424203436625505560954664)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [231609579934539693236413294055613825124672480922331106296286254980000780822540,1897345678823412162722241999133081003084555374283762356407596112915756922208430093,15543241093599986743828690002041258539173834910545952288390184050839641725799797008421,24015403015424706445376279420250229,6277820162831970935608490604629422405270759810703178508611,2693815559385141724338364524872,2228553225847373309856448686409,28272653759460354233564789478329430361312739541865719574641821064812210506,3451291170123989365577197833055268349006536378688279467083176135272806,421299187329248383733763035960634946983529324064608368436322937195,421295974360406206508137993285608178935918841026734660927907867032,696981373615975762894265685446683538762179,51428246052920659863609043256109337659925252753526538473220549,6277862067006916487256961340680952092347189079464335550918,6277862067006916487256961340680952092347189079464335550919,22068380863841272622072378266528203,51428246232511077318879198098138140680392300896587965774866892,217629966953473944232962510,1742350739330183676772484214919250819459538,421299188530832643557857158569646922739548401916740491711140506073,478751154579643595139328474,28272990799936128976732347749349608934783459512416688597608309597859654115,28272990839433863273255035682628332256747972048400601763962343942885124588,231612340956642207934456212464648859276602255361118980383625476340005155023344,16876945707096785960011804034148849,2535592585820304750312342202866,28272909946427615430495597315661598802926182007298086264219330753810835957,421299791328806572453218648486816565756985177994407925649482623478,231612120100754170908351945129535124470555483546985514941980647329030053734905,173312433731260743960930921743520617750586269366716696244914568434966920932382368383372920296873898256767001899488494516425894398,9947330290731915309670742388891818123155646975]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 899707905392669949159215962698649904990652082766180963235397726014603178660850759870632074029746542956157645992481005611468787961456725164791906485786333135892412963883247724043752464825366099881726547628357647407060472172136891036629943711829180676925489493991045863042464515137444839924171918196325364247354527751487385705068194963494444173550873830399311785619879228782333803657732124591102383970983865775110289347504613524948515435796636409861732974859325741723344165066198244545740305842919867661181377374832999356055350404758827280826832693281659092621870472717183114276646586706801037510097149146355114421233966948274525239489233938300040945586768275348428665664439342360799698901369474313571982062461840722834047084768880175360428815287985411531600273478008224850215136412470473634405953019086418137025992848899007266574917418752353163900620678632040466997076617149621629547630555067922347085314040545163905635694337509044039580640948749858041609999507724196963894585085509604456408648811390946566278824955338083551475138825270133848394919388894353911126880081246249429937739508478415832968192331890850865663984050611742301047250149798805673274695286082744829958888951236432623416281498229428013682725853770626110952754891395336980505923150776469619923290648531087631007038513669117516023408046369205084053088335846770583567211098008895400673223649267855406025844690176280844944053519847948817734224236575646351003655161235604662633410874122633949342401949298246971124356433109260066801942145492764389733521758482207062311325813627222109585795682600640585691275632543461952999966072787507141350185135576790234658954518289688180065719596948721385269353120957018049974277696348976867162117965089883187935202602305455476138586220397196050698518816686353349419347800405075969658953733418500495561537962791421160079366504972369445050348107157747092565757553957925902534811201125507027654043921571655559133183121481997491203289104417947985709581993963318197039214653139404482877855936520237687964801568806676619037134880682530093789254604278569478007133883392189250825065070286140520751970133878341025123740904075384128863073771622956618535059580973541960083944963516727804361615530629545154374409883015772633520003339542187984770283058855921937715913083854625823839780760396827140116892459933848751416062036686146399531350618151869547919551458723538987605483372062338800221327265395910755884112139950230233245237338264693918653361426265796203794918370817854633708774421021922236557993702942860640988561476710005474525565319329496681555789334179450067874118529230295024965043936066589804003403007908273837577180489156711606076962653692675577285314110948626641660348769521971916302377364516159090843209114334629768395600652714048124326940905741489286525440079044782830673539022055266706260652813131258329585611640856030680274343327289099443266334633427990480576144201515103663976378327778613972817295671116496457810930177341258021130537280586644671270400299152049085)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [24340129586531653170197406130940558,25962128094038380723412692422666896,3451222058932581874923427324344156422414592111336099435687961521728145,598938176717083698697919056341292748188330,25680714168521618991788,304685908990877877084531373,3763492480381408793662777600687,28272909946426811740856967294514208511188201624941779603432768433716374197,228510151756182759500688054,6106159723322594537341626484487160357705381352192370027198,5591178351076607832247561110278056999576384952768884878021,18499786111760451003080585176001224,696973397761173752458366480077894745860809,51428123453277390592500374589321028306504512028669036004289235,28272842526811477828458443941678063602204717658814196260912666940957698773,308312834077754950122187479,3451292827681464754118330401687834166014530058806534394785623711328996,28272909954654535713513528281810250103265912262948418198789250743608453888,10142323978210382970821081371683593,231611678132848730290393657089420064216344770711262610055299005450215115631384,28272249347095908756358247537584941584678347740335483966201301619011136283,20284826335856732030056890752543516,3451251682433766847110933209446975608842520931727821975532766550731549,231609579934538047731855972849571670204493907802998795848826966382114741070628,51426725808363558581931885978023219823364983585868962799233832,276871021986051799087098665,286549955661304589926705971,232139881090491981160164148,281713662087026933195385653,3451264850086228344181022556587363288249618133685222500561457931266870,3451264850889697366310517694358344334420199434946323997452854348917559,3451264850890285892489792107787788337659551658410639573997717261036344,421299188334685186948436399456483453987781078445574939335527410489,421300393685227205269937951022685325464479994082677244338422328122,421300393685355912046387908465512911345387069410964764258867784507,421299188334691173259142906834836416280855884340823450035223440188,421300393685343939424974893708806986759237457620467742859475725117,421299991901787031058991057372463834306702127298671134551695600447,421295974409446063815846436753075283804728734902534312837783137088,421295974360433146002577325300423089821908963754508920134361852737,421294366931990313935217348663659699971207502793518618242773855042,51428123552052613509920921663437593807442986898248141624486723,421294366931963374440778016640868447554846909548141167206576073540,421287737822114271904033503604329485879497441217805497281203841861,28272963851510605271382131429013500955181826391134143366437416122988276550,3451292824266819489782591483048106964753273965278841579011555020155719,275661653210269060995623752,3451292823463252468754771726288610311330480815147837041768312430046025,28272990841077358765630211739270892580492548651087127081684638906025683786,231606708471018956805812777502318712862613688808052213732540595610557674335051,3451287890363514601743472003721443399817287211953951359839945758649164,275663424097700137112972109,3451292827078961067235824465251993784203016137061284686596242595556174,3451282953449015445239274920240561295133428806040682580169639111076687,28272586346429047198531380149703681562415006371497991478473792387814959952,421300394028506206423897055294955059546149251213274807707549215569,28272586374403227348327247973432459224743203994185118164644653814179605330,28337225564670246955859,421299992195915427060911282865510080530524085292215637008748817236,28272640266322381499813965197517932129467214881832617533481691702004984661,1263255766827695813455123735332400299158358,28272586392505585357729072325614797909938747332061907618280836351225408343,1742361375101885261485782379882252998781786,3451259913572556380562896091679812293128113723187943340304217184578397,304685908342177011812838238,1897366487975846554487990251260296296554714550649910322364312691671580640821029727,28272141502371922865678780624402620601789422489822659607994237562616458080,15543241093599986716852287485701187159531428515783738276134236187607306735968044100449,28272761651909797338874987137899168615163543099132473001076174125962537826,231610242596561967725184356740672277830371639045739543774802015793128565812067,3451243456518604852322582948221329601256297346653397553189661881838436,231611126074020832269560953730425194457852531987360227567394635298113955736421,15543100271420125671409626472076976191906189138573354588904946814047199755967321779046,421296777829506159138720408997469439894346074965618152478195755879,421299188334640289618137594118836236789720034231211109087807187816,421295973992607276700324667279604892419844636958237271603843345257,1897358339939009978218581699152420040713210943022379260057830156760801179141057386,15543241085456478046024114651205963931004886265461460790197962663376051780068994100075,1043083780656795673948338939404695290082009433646037967430774854006070600804374869224390568818,28272990818039692459425492555692123239138993543289213777395704549105642364,28272990799935927545509475774598131214634484214972944069032734952107977597,231609027349946754650369045234650997270590007751222549242710677887338491063166,3451289536270713764175059985366486886346555327268305928494317783395200,20771713137714435128307309790145413,170161874024156651538598299407867456403,288967659726609860668205973,421295974360472057022169623259717344726895202073624239682386045849,3451282953448108127061695256094626782315477252804856290535557429636001,51428270572849313717830762368153848142567457380216057080753062,15543204033797615251385695973356092522961608588871002192148948889730638912134428666794,252573766324358365349282878537070390191,421300393317428275462124625006048214982126463030949398532115049459,421295169984137736258074213730487416935587122216927946034153696244,85080734004738746006905368801891888124,421300394004082059837607000423107962947033160871442701070181510142,421300393317428275462124625020669885502053751324538284440651475967]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 24720082966401762094454854656007923086237545902618186738927004197116046678172928879929878188201990550606553365078117235385568637315385772159819925619482144201114266820830462065930214054999805650874408429238628603700735380225213631517531741969967294921669083487149558598403709558279839029042230076768858514722582415521160684478806331789691200098188757962393328829792262377528543089032260321534605543730763895220355303496720637650713969115315711875713434418775333143233888060205008958338709351170912772483851682630506510687242487336780074859797740513592889842745810911137039437314013249610777926084760192238457467640146712274349553110337743362942482501599668425888127114854057391954854082136270553235220806944861404034991386751590662883280195861001494876284722015901190578744384431171128547933390355254174186189497596870180698522279492789506744045029334069036092085317081608633856103773103610673069802387742137135541680561866457653812307633381452509263211206280201217113383824103454150697791584568486045588820072318885745543700358372678868879825883539672142624807623681497682667354837419717265988201287313285076093289605815935266478223449965950963762355525212220248769750789478918312595643453015969674930432696749022055132001137546304694544083484736599633947670032153340708492933620641085576416034589939114614310417811126632946000114728905992285892034204627012377838643376667775709056885966384740448231923323791592048878613389576395073707854192383246899516677061976134139466753795758961796868756207031277208637316079844494013002486622625255895588019504236584204572767413161706687291347460341890999466580718166599183707990422369739662110896195138502407260543685096330288535643487430318064775765655292253105728037386383417114544879850460421654844960574682494426857462472577653744969016798633195522332087161764095992235929516236025008981970118809229617831213816621394034631074041025802652166276447764708945746566096911858424477997094630749225023899150264678138550849611191492547477947385535987234606526538863656995364919609127508766080366995703645481475439908260542305991397545262833727758272785988004412786482603691317959777190817166017671046780085014409544884497851327902084979573775561549870151428057333563749220581299976914331320216233392591341494295312786201565663629765339660753061442016108796928478100170577748680253023368513094205638636479460813018729382066222993045686011092018407137329309782318021520379295921773086373368016164429884493226492973239359910573083917446318907667694182902562148075661596487695955404097089023470237684748398894231078868680030880103233785576046904885698092188290003234795925757546866673721611058513172882973057785007867829368645642642896592644708142964450304954442399183575412384592754811453435569366275073440890224078947338836092135481675756524786525454316844515691577377321091323594319631960645570805560462153093199939216535176872603867377531921814224709003956817653601597212828315257211350799221839508707145828411708631946183201571013309327289651180804457322772961733351770090560238378847661208345640467640534463435476892282537131470149778184997031663047633423865852668368632727837108901036833657897208783057392594406704406946180194318502441336334080115466493094361413563310583579434373800945100489117994573047015139130197153452015720)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [3451292827882920553788910719082169789095233681155425213183297494363200,1328616569487384284585354351132468401581125,28272680767131876144203258393897966125983202105297190429444753969856818252,6277865060162269740946137984393776663176770649196351368277,28272680706242583166594961844361786928104597317942318978441563570196360286,231611347037682826742065589887751610769609722492568963703441660405351911435364,421299991705621615517450776124242452538387745900224016212498492520,297422760919493896913398890,28272990806519954668037962128070366098102844568104559779226509499692395632,3451292822257803655457699679516373439286426157877749241758724939754610,28272761640389055897815688731185514139385120465674853912524663742373735539,28272586346429047198531377592120483065257569206526700963827849389009185908,28272990846016885544437686418534466372093907805011584834230343055445503102,421287737822114271903141239660850143045841867872044433221950549209,78203559397332747697841687346492285540274990677551477439506270270264254331468690501013767342145481956,19064335816264037941446226466222118240489698809237038450711882986413416157055459405031,2466248593722326672720104008936,275662981610126310831697129,231611678119307872886438412594928544497408115608578128891994744605333865803038,51428123552052613509920921665385012145778025542563745190292775,15543241093599986797732127486515579417970122705864662563909203883474513789307787324714,3451282953047280862337702613223172132387027016372935165450687652212013,51428197013063352155165560502882517317445355006835115363872050,10385831779219303918521697246162229,6277676490278754709723768297003183055149198870757608729912,51428123564025234922935678371309598295389816039585144582352324,421299187329248383733763068627742171393621816548570681886071238085,3451282947622957716622855507255014197497880775509856341740616680910284,92084773511345073322070761314972692480767609449938,95279790643998298072384621053183778694300104541652503536292555779143420040683764306452971945072258692110515322974734099843799867445893639679]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 51895896916909739856725401989587129917493043197371552007752674571040006808662847896076217658700319597785336948771839632441636910059840395924273798734251503496131125306447703105458892674223308819791078551608718802015674280966167162681604430023761596836497000131604578467352078094768931206922450742596874778101585649156917839088899485009485057946348669827366214368102159557865373664044448290345055411516519379545981124366328145360110021000451200402462981539353022624864866578446127312394739004132868753064990937402265842974391954374391541122861709372155240590286601433352070999386245012921058629722146330848129364314177215885204632032995689178534305120844566311829792752615721785923580057482299182638293913382159847649182915387130787165666913603647183072856695158161285403805345036188930419815564676949838622505308470404322045723938713532181503336828472101204793868010215874163227560911014023570803077954199956450589583649873861025134268176934460255245686329156440877858800334880155054835587705350496271582560640915798069993863788186632770946190142469818055807533511707855953114702372266230471270623282049928437699521963750575980668981350216034480387112687073147140222469645954673786451805245647825607984997040919785896907380689501089599597888444166054214483468272534275705310064723145146579104500465566156887212190914529634871247957521583213089223494691222809358588245278546457346954831880233179834149802457750477838969938113951569151145207915934892092085098735928945374310315203821351133905122156515980432956985607358149798359119958655976646318739519052742784318391713207413526236090400898574244565989284584784776643379664981585740040979488723361320762930254632463948231336187023468831836238993837782904843007969940993310825685450337648966768240368738042567457963290366150785857335724547077997494230681647845577820663665431236258178765949937421939245452803186908933898986114074089495610284668422416724954445124694119234120763401854517858193011322792737205155828994614389317793005160600181086693664013811826438658183725179923633047494558918851270447004484390796070276256108440733874099147699399639914353078585537719180633621787768015057435727953130547341686272308502546479939890737794891644206211306081839116900833004822110729510248911815971718329266323792789542411487720714791519465666226950318143984446971074689920323105376243842905222141987181946870591648727334165173843602532039687539131259358158589196828696084214084579160072313378720259010509882048806237109289002042824226700475240653720857591247878997660021198341727596829557176003846380742464277600627535456973651097158723689531343065848667519862822777497728992941052059665746225683826391284732489653541287002077826093071061099536468769468456577075045891830216610883887735978291062551913222579367994693392263905166921751658768354065578142481141290998945831529654014515090553289615516813139188825937630501872627144581587043400637070304392876090204779750795510461)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [257528356446190113173712407,6277847101230150218811080882366597366838022424455376449135,1897368297006182799917719361176842680942982658078272341148119759662752423591980659,25962128096456822802563099506814581,28272586392508598366562057932381422752649169778218241907651841930315607670,766340584351430235260859538657342045759721169573293689,28272869439033691438683146814450126504400909956751898207061026421677141626,212686865038479994162790933477553122939,200733549237252685483094919527120711296,28337333719231024770690,231612340700491445790620160765587851031328288890514867591419033250841180417669,231611567637446430702175709746217564730347311617016599472393342219868106567306,2476175087612057426159769202315,6277847101230150202468220726772718372676182871628857126540,231611678065387979351196311700582148553063477397445150855099182479605994270351,11419370061872261482379414326597053604181880468,28272990846016884637191345663608381557488431409396985970262589008902532760,28272963879476749750132614998377722589619761274670765273306224646503706271,28272909926673324326957814037422234626987046824199551497584605731329846945,159656301661703504979780807983852592645851966229021405440413388071585743124979614294159050,421295169984137736258074213730487010980378664705235850421685628626,28272963879487597464666755846129287451515968069615541790714088396210745043,421287737822114271903676626326333809372487361507553262135638666964,421287737822114271904167242720701483081601147309551526088770236414,51427534974989698091178764318474742017960307516976451856805887]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 31432063064202745763371403110538442419445755803224678197070449526170459080197818778377819766078569222457396826248993741884760581715802804160858298968308629915945496260670346396518769324937724614297766966260881792454406309473879411521886112326342304786954208173140605382878985613096297768256565541342906660912533529171253750998036301683987062957541153405447996812109960149644860165841308349559276690811829671812349161230585734065018722735544865500434164663427313421654262558831563003784641031852078409602636940201464498412843244191671329804000065120178981699851736825857471375399101610215794680175833719069449524513579491249426286293756259747563696570630628870010447742213932643729767569539024891534070157507710643551077792388772191454477490648971812661172541199236865982156093884352411653298706914612211948213744181142638898811850270986741958365077056459215080876937770297841411386316845275200618270959893800634246910077842050072783511233736358609770387143527079315783061451307195400558472660198045521704334018071800191760125485897802774305429084491538894184546915656348573159702337448981273936492377099731160053809460981575895116989168902259042892938574310240062754304206668696312874404886077068550097232265906763220717802028974667519865847341316509353386996465712780774517074262909058103141662066987418563792227068490301121354312373454984127373609374848370796623717838760444684994700851351300741658536861016394824408655070402728808829101132651570130175444416762457455048262479171007484987331661551339656005875246268889090476755337642908088700162891686278161428948708092519245644180188509599941740922674626962418792281311797458516536284068600770978599860340401386811849401887078986071066800055296474913610599991919201011116760627231281113860493565408177138206384784766557434390504084642450015077586315987208330167644258103503725089953173547769079053451510249398193916009946405389476175275452437565981866973711264274848806536831993168101835442761112841223767290729359251430219732947644937318143443768433918102824327049144640815773478843445650130772033626271851995174677500496972353646212355452711676557949215967112584253166224222795542685159415971615429128774289193741665245769709342845593304375411344514785623881558418187048333219823288626170069008811225464335028885852107062963207499494047856587861782433399818890738434767989774117302074034234877309940504662597645965628335171508751025840149034959247135508013993898009382086305759433809097015868911731196983936603830850041421654243769178175721801360784315631585815498602896025174881001258419483193393284985579204354245121712918263549563472902571232624039295269396261120024017821976260777132208382888543907279521320428341397787283813117181880713315055922417389798748678438628412514239591786162486752738419353748256630228488562735023518821359711611998785625623115112658474474339136163263871427162302622960)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [51426725808363558582051665371179340635236426155879937749725184,421299992196014202283828703420561512796089238521435990747059236868,51428197183674303550674663099642413924791427449933636899876870,6277856080696209979878608378387876077526120954135464816648,766317930942230799524879766354429246842727532244414475,421294969116882203884289770984560854337160883819546159585715990542,28272748173582772599157840393404465426980801463831829227358715756328431632,6277676490278754709719115999186302957346220136382093242388,421294165647860074389151994551683543965748704390174983190538661911,421293964780604542015367426579189932924132191578538877257971576856,421292759577071347772660770107620677052180299926293540163345100825,273225233440678714296918681772962658949476433046694271897859288907619578884125,766317930942230799524879766354428656528887379986952224,6277676490278754709719780613015828308268375242318701572220,51426725808363558581986331156730520393426632029053442135077180,6277676490278754709707815045975485599504183446337899376957,33797732176027418014014,504138301841847987960459583,2931567750906138068823853674816,3763488853160561473494902550849,3451251684643306657967044882994887133063255044286226379767537720537410,1897362863067495810882464843867829147719810300773786779646461928991394783546487108,6277853103252133148303379015546133788007649545518688153925,766338026723564906180752682208884792264436771691344198,6277853097406126598979767342731394457142517466894957982023,51427878370725007087225719386800128982391293645520691336229192,51427535067788475571964724040662365074530029944761866876531017,51427878346779764350415522318637325588094889086645835446792522,51427535067787014070327393137744161389697313661742210943988043,51427878382697628500240476092724715132003084142542090728288588,421299389520726741181901108731382142742031574427368309832853926221,421298183458858346850390872268305430839901958495408287244755579216,696981374102634751138134379108430989668690,15543011324998991244436637506992703767768698213076749422670794746177687948059454386515,127326405935048126770882917103054236305839812769299003463506198811940412761299252560277869,231611567677939007451411283399231233100481907814388998666560914742241591210439,421298986461992851359978495211391084556631884731493193554777780696,421298986461992851359978560548266179928111509369296060422678819313,231612009659304672736418756584277167006138596229147064902411345816826867528186,156175039421855558322249305259191457004148341622191967362457077035909791427096779468812799]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1821508514787564764214011505339143901642668226956602997750984833934270427366765614724576369270394794832921972445720908191614665823976665921338723861571283775540419206320938472363202124787376393846875077659692985824667443344404725450894098671688066480970226518716943281192125824020273951894685028007721800365702886651426732361623113924922725388465578684965464787958554696260531585208032795337201151377099336306032286967767920508127350288446366430950028286944351931929437692729799531363854576640598227843753131642515893387133902914918219897488788833754694718564736993113089991310937082698629148399648753089213218178033085156933539234261233200714461816373937190051365298944977057662322700778631613387044659880984984399075508898782246879437416256099379370563674366489842995379973763355424196872978052903171162376932689136665718428926214939817838458889638689258320246714243321466206972552009285744476388106970793845806195938112548815073585332516252808409040206704553797032451465463968748688122863174358731956483363703251336833890571655370071827712791276416783120231714586987968186535014122761395208566018015705016185636827456788874754474615959456673457149691439872674498379439652827583834993529008852240623108154432203359817974067248746487172490104916621989178273103014809585909661800305357607861987783398537084075469595170891180854435853894109081431430067965782828489662879502263574470821773780513351639874659125688478561758584602718843109473818244836967681870837268193659959667369224086743222766965355159168608926210806577122230297936291865908234884644542735458205472590099977887428762514976324065512914343366509142731870221366287082136621021225438449038140744046823247915855195853969382242696761707949853178369437962670910822706466317330601169337067454740169694792049420442340011994896415993367008820424522431911421844675053620646165649981923131370743618852234280478801030298769709251856489921981424466822304047806878273210842156596545135231593602505469788989913454489379941160877248526918966553865939886327501157691539906761482080581224054272720750723795840730743673542310697108935243342241616003446073768829867216614840801792009850528547491637703315071439068005945187312981609570968174950489598719154468328751335971827162468772389559055836653181815295615828165563460719603584799300864908484771895041116618226525517840233208599548718024903621316069426064480736664577453491809716418981200806509433426534412815720203998627075485595156944671812122389505874126190002196345568538096259328262648255510666357933179228310217702487065074870646013040033429229044011063419227704891669862159719150090503070676642895126608505769002446157525300034866064562401661089878973575521253828350572649982539368285550277522342809796489949124302760639663797138881685339187296324632123998319336972581354573371327525181807326587511128892560199711194960667960372601918887134466291166087211653806929463674921548362916657662695427022090691690951812487481074484892735157520671918533532526045323286330033401484875679519050367008825235510509963453)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [51428098933348736738278624903734263251541978116637351386460829,28272141502371922865606926625191398363410123710251672287818508378999403232,51428098933348736738278624901543703526734054046009304519455573,51428098933348736738278624901543703584763231275295448866665322,305894834107810018108257131,1043085768978199341321554839199175783498700693539807508937100033581865814220257455747588600703,1043085767703300646003078155911553025516025877454944472824894554079856344879854270556272866197,421298987344815045528614579596671743437744006806604538247703344027,28272923437917271244653437563353947722766497827932895263041025506589193155,11630794999439231353577970061371859338681870159662323728488773452204793236877845983051189791209624855606038807789603305531422153582097407]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 247751695591734731788241366492058785582539724977221594899030641971056826647979726615554947729876815797673062466724913846034953028289498099146466933692291346070127291640615230756813906673583095145500029007530967071446836086581750730397027015500326029503456459005212947904203581200250263866946867570823553518844976868128531958676749332814297945056020198517285493571079035772579480022172406703384263109536604897317744661442969958592104494871483049244922424111058362009188228631187739160186337519133041964903422567199975810977853903906645994001599728423557553511800438768808798134393838655874069596707346133006531891607099437036777045648244838207504986282840415451724697138926901231120030007566136618566759737043610662077645943104474101777105617340678703718383056826867275651786931330229909851225658678866188377325458981927618978970667912175903212026656818721317846089247509794767681631521020299817929576537321898229387627224505799404746464431672255450058064876356665327317629596472370102394256606614177858703962624387083493556623926485009653074442626558480454315698506754659453716879729098437535941625908258475637387225378176030592453885259785125597266115641670041242146663848393770574689945500168499399043988422886859476158843650692405469490472462390447416220725464792815580941046147985211012477027531215560586573339238816595250155727142787735009741645468740414792940248062709839966176151304599811056130544135224844560279811199492080802668749353919762489513141539550751305267381249045852341246602868454173627687997199175276714261893663236536425653965180187693898458078586663707354074185659645939760647848670175143346046627369698789722630129878145704597315119193228016110280052020097985876646978138750382119315774059689910521927708357241545607076065530893389654871118779714060474967278780329560701683570901339424882077184868606822780304940029599851823545391290323749461261532844712541059142925979570907290229390448964993015944919005443639445103859927067358217149982319203552090411540024622029602566276721116835342644028885773237904879139394010997867934838980350952625810057647438871635655757579102413160222816136044473107622513520764600904226533857663091214819743960499405525013156478587631788171306510820392486219084138871170940134574658072889401881534665795932616384881659670764020932671281646963448822418071143083478340537955570664733883122431691791565765055072336072360889777208001977553948674093592037148826099795089392121253224828775787514794184164953144189565944804440599997791886292092770110700017406607950587882688552408328908865403196997227402942996976448218514081082077436072794419732436351383982350377254846471332855659885746051952633676009063631631478794368090550351942557894712375241995699338835749033124736059369)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [93544669304471533145126924603812091861436447765773]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 270 s18 13312 (Replay.Compact.unpack 270 13312 1006842043043271267292778644064310174321583889899145300672844680910987957638525399691057786631729000832410256475451604690097290858812827641871664071010908140791127396603678843398031340944902631901255481178177717408327557323908436663617502015285136297838300816739510122193294295643598719099189331267989716373155986372485863993520404691491231487002361947513959288100870196325564669509040326500385869229267498632349246509736481278966457026518708054683341601036644161782438952253046552531791356733292332830493477128745279899826904286191283408744525383323406974566937443566786137508813313593096083259334572560061304054206242293195144411086371276159227683127412174419375342811321555784364397114047239648702448298412899113091303112496921258533939949112027099806419132114697193266976567927731985858810336639499762470043465374772182766730956166331690429471468761945448199668440370989939016198312548329896660812456628761122604721699718725992660092629481304782780400354215286423575821910324395963267362666154280539197316258503404860095989983875164682242901378629023695518576336156627163244897499224732677238927763743079331563210017794575184734864884944159316017266225433161985563593225436153759454359011447968746093312871383430328318352040056054576503111195732320898794847250923406101186951703385360981429417957296494231194522915267236441259398042933372471272890768966117057863159567953590967228498829594022858515296983020267225015589657476825224889624)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430743064140122955415139811437205491154623299857148511518720 := by
  have h := step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))) 13581
  rw [show get s19 13581 = 115792089237316195430743064140122955415139811437205491154623299857148511518720 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have bit1 : assign z 128 = false := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h1.mp (eq.mp u))
  have bit2 : assign z 93 = false := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 94 = true := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 22 = true := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 26 = false := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 29 = true := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 30 = false := by
    have eq : assign z 30 = true ↔ Seen z 29 0 := cell (x:=29) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have bit10 : assign z 63 = false := by
    have eq : assign z 63 = true ↔ Seen z 62 0 := cell (x:=62) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 60 = false := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089237316195430743064140122955415139811437205491154623299857148511518720 : Nat).testBit i → i=45 ∨ i=52 ∨ i=59 ∨ i=60 ∨ i=120 ∨ i=126 ∨ i=157 ∨ i=183 ∨ i=186 ∨ i=189 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195430743064140122955415139811437205491154623299857148511518720 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195430743064140122955415139811437205491154623299857148511518720 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195430743064140122955415139811437205491154623299857148511518720 : Nat).testBit i.val → i.val=45 ∨ i.val=52 ∨ i.val=59 ∨ i.val=60 ∨ i.val=120 ∨ i.val=126 ∨ i.val=157 ∨ i.val=183 ∨ i.val=186 ∨ i.val=189 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
