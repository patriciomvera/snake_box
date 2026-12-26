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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 2348900355)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 9866141827)))) (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (.fork (leaf 1089541) (leaf 7147429601283)))))) (.fork (.fork (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20341837570051) (leaf 37934023614467))) (.fork (.fork (leaf 37935634227203) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 90719172731011) (leaf 90719709601923))))) (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 7231862348606289805445) (.fork (leaf 39033266823171) (leaf 39033669476355)))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 109411541508227)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 22541666164741) (leaf 22541666230281))) (.fork (.fork (leaf 40134926082057) (leaf 79791760605864921497911300)) (.fork (leaf 84122371432581) (.fork (leaf 92919001325701) (leaf 110511187370117))))) (.fork (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017)))) (.fork (.fork (leaf 7379382255801213173892) (leaf 7379454313395251101828)) (.fork (leaf 7379454317793297612932) (.fork (leaf 1138699) (leaf 41232558546947)))))) (.fork (.fork (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 41234571812867) (leaf 111609893707907))) (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (.fork (leaf 1155085) (leaf 24740152582149))))) (.fork (.fork (.fork (leaf 24740957921293) (leaf 42334217707533)) (.fork (leaf 24740957888517) (.fork (leaf 81000833945388945089052676) (leaf 86321394720901)))) (.fork (.fork (leaf 112710479126669) (leaf 112710479093893)) (.fork (leaf 1171471) (.fork (leaf 25840603766799) (leaf 81605370651179753903570950)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 81605370723237347941498886) (leaf 96217938927759)) (.fork (leaf 7600770206283894702214) (leaf 7600842271574514024582))) (.fork (.fork (leaf 1187857) (leaf 18143082831885)) (.fork (leaf 44531361882121) (.fork (leaf 44532435656717) (leaf 82209907429036952849055752))))) (.fork (.fork (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)) (.fork (leaf 7674638247921714299016) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)))) (.fork (.fork (leaf 7674638256168252833928) (leaf 1204243)) (.fork (leaf 12645793161219) (.fork (leaf 14844950634499) (leaf 82814444134824463330082835)))))) (.fork (.fork (.fork (.fork (leaf 83023128322179) (leaf 116008477155459)) (.fork (leaf 85222285795459) (leaf 116008611373187))) (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 7748434236364146507923) (.fork (leaf 1220629) (leaf 46730922074131))))) (.fork (.fork (.fork (leaf 46730922074117) (leaf 83418980840614172431630340)) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657363) (leaf 99516071190675)))) (.fork (.fork (leaf 117108257235091) (leaf 99516339626131)) (.fork (leaf 117108525670547) (.fork (leaf 117110136283283) (leaf 86321931657349)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (.fork (leaf 117110136316053) (leaf 99516339626117)) (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 117110136283269))))) (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140563)) (.fork (leaf 47830836387863) (.fork (leaf 87421443301523) (leaf 100615582834835)))) (.fork (.fork (leaf 118207768879251) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 118209782161559) (leaf 100615985488019)))))) (.fork (.fork (.fork (.fork (leaf 118209782145171) (leaf 118209782210711)) (.fork (leaf 7895918115861830975622) (leaf 1253401))) (.fork (.fork (leaf 31337759301653) (leaf 48930482233367)) (.fork (leaf 18143619751945) (.fork (leaf 31338296188949) (leaf 48930482233365))))) (.fork (.fork (.fork (leaf 48930482233353) (leaf 48932092911641)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 84122774184073) (leaf 119307280507029)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 119307280507017) (leaf 119307280490633)) (.fork (leaf 119309428007049) (leaf 6789122479188201341064))) (.fork (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596)) (.fork (leaf 7969822186296669536392) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200))))) (.fork (.fork (.fork (leaf 1269787) (leaf 32437673631771)) (.fork (leaf 32437673615379) (.fork (leaf 50031738740763) (leaf 50031738707987)))) (.fork (.fork (leaf 85232590831888008332066826) (leaf 87421711769747)) (.fork (leaf 120407194837147) (.fork (leaf 120407060603027) (leaf 120407194820755)))))) (.fork (.fork (.fork (.fork (leaf 8043618172539877081226) (leaf 1286173)) (.fork (leaf 103914654638235) (leaf 103914386186389))) (.fork (.fork (leaf 121508719730843) (leaf 103914654638229)) (.fork (leaf 103914654638221) (.fork (leaf 121508719763613) (leaf 121508719730837))))) (.fork (.fork (.fork (leaf 121508719730829) (leaf 8117288054694580748428)) (.fork (leaf 1302559) (.fork (leaf 18144022454287) (leaf 34636831121435)))) (.fork (.fork (leaf 17044242358287) (leaf 52228882915351)) (.fork (leaf 52228882915343) (.fork (leaf 52231030431767) (leaf 86440483642843358226989070)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 86441664234464075638292494) (leaf 86441664369572614550798358)) (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582))) (.fork (.fork (leaf 105014166282391) (leaf 122606352326807)) (.fork (leaf 122608365609119) (.fork (leaf 105014032031895) (leaf 122606218076311))))) (.fork (.fork (.fork (leaf 122608365592727) (leaf 7010483411371519295630)) (.fork (leaf 8191075032088930599054) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)))) (.fork (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)) (.fork (leaf 1318945) (.fork (leaf 35736342749213) (leaf 18144022437905)))))) (.fork (.fork (.fork (.fork (leaf 35736342749209) (leaf 53328528793625)) (.fork (leaf 35736342749201) (leaf 53330676293663))) (.fork (.fork (leaf 35736342732825) (leaf 35736342732817)) (.fork (leaf 35736342700049) (.fork (leaf 53328528744465) (leaf 53330676293657))))) (.fork (.fork (.fork (leaf 53330676293649) (leaf 88521357631641)) (.fork (leaf 88521357631633) (.fork (leaf 123705863954589) (leaf 88521357598865)))) (.fork (.fork (leaf 123705863954585) (leaf 123705863954577)) (.fork (leaf 88521223381137) (.fork (leaf 123705863938201) (leaf 123705863938193)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123705863905425) (leaf 21442960056323)) (.fork (leaf 23642117529603) (leaf 91820295217283))) (.fork (.fork (leaf 94019318472835) (leaf 94019452690563)) (.fork (leaf 124806046703747) (.fork (leaf 8338730055520019054755) (leaf 1351717))))) (.fork (.fork (.fork (leaf 24741763391523) (leaf 55528357404707)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 55528357404677)))) (.fork (.fork (leaf 88255274414891845003001860) (leaf 99517145063587)) (.fork (leaf 125905424130211) (.fork (leaf 125906229436579) (leaf 99517413531813)))))) (.fork (.fork (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (leaf 125906229436549))) (.fork (.fork (leaf 8412490009117514285188) (leaf 1368103)) (.fork (leaf 25841275035683) (.fork (leaf 56627600613411) (leaf 56628003282983))))) (.fork (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 96218610196643) (leaf 100616656707747)))) (.fork (.fork (leaf 100617059377319) (leaf 127005338443943)) (.fork (leaf 127005875314855) (.fork (leaf 100617059360931) (leaf 127005875298467)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 127005875364007) (leaf 8486285992611741450374)) (.fork (leaf 1384489) (leaf 57727112241189))) (.fork (.fork (leaf 57727649128457) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280))))) (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 97318121824421)) (.fork (leaf 101716168335525) (.fork (leaf 92919941079177) (leaf 128104447402149)))) (.fork (.fork (leaf 97318121824393) (leaf 128105521160359)) (.fork (leaf 128104447402121) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)))))) (.fork (.fork (.fork (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208)) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016))) (.fork (.fork (leaf 1400875) (leaf 32438747504683)) (.fork (leaf 58827026571307) (.fork (leaf 32438613270563) (leaf 58827831877675))))) (.fork (.fork (.fork (leaf 32438747488291) (leaf 58827831894059)) (.fork (leaf 129204361715875) (.fork (leaf 6862972516324592599178) (leaf 8633913991695816810634)))) (.fork (.fork (leaf 8633913990596238000266) (leaf 1417261)) (.fork (leaf 59926672416811) (.fork (leaf 59926403964965) (leaf 59926403964941)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 1433647)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870))))) (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 97318524510375)) (.fork (leaf 105015105872015) (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)))) (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)) (.fork (leaf 8781505959233624260750) (.fork (leaf 1450033) (leaf 26941189365801)))))) (.fork (.fork (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (leaf 35737416622121))) (.fork (.fork (leaf 35737416622097) (leaf 62126769446959)) (.fork (leaf 62125695688721) (.fork (leaf 35737416605737) (leaf 26941055115281))))) (.fork (.fork (.fork (leaf 62125695672361) (leaf 35737416605713)) (.fork (leaf 62126769446957) (.fork (leaf 62125695672337) (leaf 35737416572945)))) (.fork (.fork (leaf 62126769446953) (leaf 62125695639569)) (.fork (leaf 62126769446929) (.fork (leaf 97318524493969) (leaf 132503030849705)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132503030849681) (leaf 132503030800529)) (.fork (leaf 7084346957107568115856) (leaf 8855301943827497320616))) (.fork (.fork (leaf 8855301943827497320592) (leaf 1466419)) (.fork (leaf 63225878470707) (.fork (leaf 63225878437923) (leaf 63225878437907))))) (.fork (.fork (.fork (leaf 133602945179827) (leaf 133602810945699)) (.fork (leaf 133602810945683) (.fork (leaf 133602945163427) (leaf 133602945163411)))) (.fork (.fork (leaf 103916265447589) (leaf 103916265447573)) (.fork (leaf 101716973625493) (.fork (leaf 103915996881045) (leaf 134702859460773)))))) (.fork (.fork (.fork (.fork (leaf 9002839869819446395028) (leaf 1499191)) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))) (.fork (.fork (leaf 105015777091751) (leaf 7010591510958326464662)) (.fork (leaf 9076653869361651925158) (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654))))) (.fork (.fork (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630)) (.fork (leaf 1515577) (.fork (leaf 66524816023607) (leaf 66524279136297)))) (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 66524279021593) (leaf 94298575369917379513745432)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 101717107974313) (leaf 101717107974297)) (.fork (leaf 136901614297269) (leaf 101717107875993))) (.fork (.fork (leaf 136901614297257) (leaf 136901614297241)) (.fork (leaf 101716973658265) (.fork (leaf 136901614182553) (leaf 9150449853405299277976))))) (.fork (.fork (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770)) (.fork (leaf 94905178124558541550665754) (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562)))) (.fork (.fork (leaf 139100905971869) (leaf 9298023808194401697964)) (.fork (leaf 1564735) (.fork (leaf 35738356244535) (leaf 35738356244527)))))) (.fork (.fork (.fork (.fork (leaf 35738356244511) (leaf 35738356146207)) (.fork (leaf 34638576148527) (leaf 34638576082975))) (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 140200551833759) (.fork (leaf 140200551768223) (leaf 9371810785588751483038))))) (.fork (.fork (.fork (leaf 35738356228145) (leaf 35737953509409)) (.fork (leaf 70922862534689) (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)))) (.fork (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)) (.fork (leaf 96718788228421268019740704) (.fork (leaf 96718788228420168508112928) (leaf 1613893)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 55531042054213) (leaf 55531042086981)) (.fork (leaf 55531042021381) (leaf 97926681079912863791333380))) (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765))))) (.fork (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 125908377182341)))) (.fork (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)) (.fork (leaf 70) (.fork (leaf 198) (leaf 6912811079)))))) (.fork (.fork (.fork (.fork (leaf 4899528711) (leaf 5839052807)) (.fork (leaf 6912794631) (leaf 807167736395659413314345648134))) (.fork (.fork (leaf 13893181639) (leaf 14430052551)) (.fork (leaf 15503794375) (.fork (leaf 13490512007) (leaf 14430101703))))) (.fork (.fork (.fork (leaf 15503843527) (leaf 15503909063)) (.fork (leaf 14430036103) (.fork (leaf 15503777927) (leaf 69521130762156212991049862)))) (.fork (.fork (leaf 1646665) (leaf 44535120453701)) (.fork (leaf 57729259987013) (.fork (leaf 48933703852103) (leaf 57729796874311)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 57730333745223) (leaf 57729259986953)) (.fork (leaf 114912455614661) (leaf 119310502125765))) (.fork (.fork (leaf 128106595147973) (leaf 110514274869385)) (.fork (leaf 119311039013063) (.fork (leaf 128107132035271) (leaf 114912455614601))))) (.fork (.fork (.fork (leaf 128107668906183) (leaf 119310502125705)) (.fork (leaf 128106595147913) (.fork (leaf 8560262142083443753096) (leaf 74)))) (.fork (.fork (leaf 202) (leaf 7181279307)) (.fork (leaf 7181393995) (.fork (leaf 7181262859) (leaf 817072465783336024931681452042)))))) (.fork (.fork (.fork (.fork (leaf 13893214411) (leaf 14698520779)) (.fork (leaf 15772262603) (leaf 13758980235))) (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (.fork (leaf 70730204155725631133859978) (leaf 1679437))))) (.fork (.fork (.fork (leaf 44535388921925) (leaf 51132727140427)) (.fork (leaf 44535388921869) (.fork (leaf 51132458688581) (leaf 42336231399437)))) (.fork (.fork (leaf 59929625469003) (leaf 51132458688525)) (.fork (leaf 59928551710733) (.fork (leaf 114912724082885) (leaf 121509793849541)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130305886871749) (leaf 112713566560397)) (.fork (leaf 130306960629963) (leaf 130305886871693))) (.fork (.fork (leaf 8707854109071898083468) (leaf 1695823)) (.fork (leaf 44535523139655) (.fork (leaf 52232104534087) (leaf 61028197556295))))) (.fork (.fork (.fork (leaf 43435743043599) (leaf 114912858300615)) (.fork (leaf 122609439695047) (.fork (leaf 131405532717255) (leaf 113813078204559)))) (.fork (.fork (leaf 1712209) (leaf 62128917192781)) (.fork (leaf 62128917192777) (.fork (leaf 62128917192721) (leaf 101553310987325458780586000)))))) (.fork (.fork (.fork (.fork (leaf 101553901283135817486237712) (leaf 123709085556937)) (.fork (leaf 132505178579145) (leaf 132506252353741))) (.fork (.fork (leaf 123709085556881) (leaf 132506252353737)) (.fork (leaf 123709085524113) (.fork (leaf 132505178546321) (leaf 132506252353681))))) (.fork (.fork (.fork (leaf 8855378520966094717072) (leaf 1728595)) (.fork (leaf 63227757764691) (.fork (leaf 63227623530515) (leaf 133605092925651)))) (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605361377491) (.fork (leaf 133605092909203) (leaf 133605361344659)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8043744303020015894674) (leaf 1744981)) (.fork (leaf 51133264076869) (leaf 51132995510293))) (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 121510599237829))))) (.fork (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)))) (.fork (.fork (leaf 9003002018649834291348) (leaf 1761367)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 119311441748167) (leaf 122610110881991)))))) (.fork (.fork (.fork (.fork (leaf 119311441649815) (leaf 122609976631495)) (.fork (leaf 118211661586583) (leaf 122609976533143))) (.fork (.fork (leaf 135804116066455) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (.fork (leaf 66526426882133) (leaf 66526963769431))))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526963769429)) (.fork (leaf 53332287332377) (.fork (leaf 66526426865737) (leaf 66526426865689)))) (.fork (.fork (leaf 66526963769417) (leaf 66526963769369)) (.fork (leaf 66526426767385) (.fork (leaf 123709622509781) (leaf 136903762043093)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 119311441764505) (leaf 136904298930391)) (.fork (leaf 123709622509721) (leaf 136903762043033))) (.fork (.fork (leaf 123709622493385) (leaf 123709622493337)) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649))))) (.fork (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136903761928345) (.fork (leaf 9150593986187843240136) (leaf 8265118743802991411352)))) (.fork (.fork (leaf 9150593986187843240088) (leaf 9150562459341049888920)) (.fork (leaf 9150593986187843141784) (.fork (leaf 9150593986187708924056) (leaf 1794139)))))) (.fork (.fork (.fork (.fork (leaf 52233044189259) (leaf 51133398212635)) (.fork (leaf 52232909840411) (leaf 122610379350219))) (.fork (.fork (leaf 121510733373595) (leaf 122610245066955)) (.fork (leaf 9224371956933029675162) (.fork (leaf 1810525) (leaf 53332555817045))))) (.fork (.fork (.fork (leaf 68725987057755) (leaf 68725718605909)) (.fork (leaf 68725987057749) (.fork (leaf 68725987057741) (leaf 68725987057693)))) (.fork (.fork (leaf 68725718556749) (leaf 68725718556701)) (.fork (leaf 105180088500219139439820828) (.fork (leaf 123709890978005) (leaf 139103322218715)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123709890977949) (leaf 139103053766869)) (.fork (leaf 121510733455517) (leaf 139103053766813))) (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261))))) (.fork (.fork (.fork (leaf 139103322218653) (leaf 139103053717709)) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125)))) (.fork (.fork (leaf 9298167940976811344076) (leaf 1826911)) (.fork (leaf 53332690034719) (.fork (leaf 53332690001951) (leaf 105785658228184424664121374)))))) (.fork (.fork (.fork (.fork (leaf 105785658223678075989245982) (leaf 140202833862875)) (.fork (leaf 123710025195679) (leaf 140202833862871))) (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 140202699612319) (.fork (leaf 140202699579551) (leaf 8265145767599913156766))))) (.fork (.fork (.fork (leaf 1843297) (leaf 53332689952801)) (.fork (leaf 53332287299617) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)))) (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 123710025113761) (.fork (leaf 9445746397716005191888) (leaf 8302034753247350751392)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304)) (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072))) (.fork (.fork (leaf 1859683) (leaf 63228831637603)) (.fork (leaf 63229100073059) (.fork (leaf 63228697403427) (leaf 63229100089443))))) (.fork (.fork (.fork (leaf 63229100056611) (leaf 133606166798563)) (.fork (leaf 133606435234019) (.fork (leaf 133606032564387) (leaf 133606435250403)))) (.fork (.fork (leaf 133606166782115) (leaf 133606435217571)) (.fork (leaf 8634112179769926238370) (.fork (leaf 1876069) (leaf 59930430971941)))))) (.fork (.fork (.fork (.fork (leaf 57731139018789) (leaf 107598678076773038304280644)) (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756))) (.fork (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852)) (.fork (leaf 130307497681061) (.fork (leaf 130307766132933) (leaf 134706081079461))))) (.fork (.fork (.fork (leaf 130307497435301) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)))) (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 1892455) (.fork (leaf 61029942616135) (leaf 57731273252903)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 61029808365639) (leaf 65428391780423)) (.fork (leaf 61029808136231) (leaf 131407277777095))) (.fork (.fork (leaf 128108608413863) (leaf 127008828350631)) (.fork (leaf 135805189808295) (.fork (leaf 9076870068535266394278) (leaf 1908841))))) (.fork (.fork (.fork (leaf 66527500755045) (leaf 66528037642343)) (.fork (leaf 66527500754985) (.fork (leaf 66528037642341) (leaf 62129454227497)))) (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121)))))) (.fork (.fork (.fork (.fork (leaf 66527500509225) (leaf 108807456308923179341512744)) (.fork (leaf 132506789404901) (leaf 136904835916005))) (.fork (.fork (leaf 128108608659625) (leaf 136905372803303)) (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 132506789388489))))) (.fork (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241)))) (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 9150666052579048063144) (.fork (leaf 9150634525732254580904) (leaf 9150666052579047833768)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9150666052578913616040) (leaf 1925227)) (.fork (leaf 61030211084363) (leaf 59930564976683))) (.fork (.fork (leaf 61030076801099) (leaf 61030076604459)) (.fork (leaf 109412288176133265261609002) (.fork (leaf 131407546245323) (leaf 130307900334283))))) (.fork (.fork (.fork (leaf 130307900137643) (leaf 131407411765419)) (.fork (leaf 129207851638955) (.fork (leaf 9224444023324234498218) (leaf 1941613)))) (.fork (.fork (leaf 62129722712165) (leaf 62129722712109)) (.fork (leaf 59930565189677) (.fork (leaf 68726792478765) (leaf 68727060930661)))))) (.fork (.fork (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 68727060930605) (leaf 62129722466349))) (.fork (.fork (leaf 68726792429613) (leaf 59930162339885)) (.fork (leaf 68726792233005) (.fork (leaf 132507057873125) (leaf 139104396091627))))) (.fork (.fork (.fork (leaf 139104127639781) (leaf 139104396091621)) (.fork (leaf 132507057823949) (.fork (leaf 139104396091597) (leaf 139104127590605)))) (.fork (.fork (leaf 9298240007368016167084) (leaf 9298240007368015970476)) (.fork (leaf 9298226494919463764140) (.fork (leaf 9298240007367613317292) (leaf 1957999)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129856929895) (leaf 62129856929839)) (.fork (leaf 62129856897071) (leaf 61030076833839))) (.fork (.fork (leaf 110621361578709332567834702) (leaf 110621361574202983892762670)) (.fork (leaf 132507192090855) (.fork (leaf 140203907735787) (leaf 140203907735783))))) (.fork (.fork (.fork (leaf 132507192058031) (leaf 140203907735727)) (.fork (leaf 140203773485287) (.fork (leaf 140203773485231) (leaf 140203773452463)))) (.fork (.fork (leaf 8855513644349823500462) (leaf 9372022478413690945710)) (.fork (leaf 1974385) (.fork (leaf 62129856913457) (leaf 111225898279995991999184944)))))) (.fork (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (leaf 132507192107185))) (.fork (.fork (leaf 132507192074449) (leaf 132507057856689)) (.fork (leaf 132507057660081) (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896))))) (.fork (.fork (.fork (leaf 8892402629997261095088) (leaf 9445818464107209818288)) (.fork (leaf 9445818464106941382832) (.fork (leaf 9445818463007429755056) (leaf 114)))) (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (.fork (leaf 7852679267) (leaf 7852679219)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (leaf 7986896947))) (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 8255332403) (.fork (leaf 7718330451) (leaf 7718330419))))) (.fork (.fork (.fork (leaf 7718199347) (leaf 16577896691)) (.fork (leaf 16846332147) (.fork (leaf 16443662563) (leaf 16443662547)))) (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (.fork (leaf 16577880275) (leaf 16577880243)))))) (.fork (.fork (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (leaf 16309313747))) (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (.fork (leaf 2007157) (leaf 68727597867123))))) (.fork (.fork (.fork (leaf 66528306159717) (leaf 66528306159701)) (.fork (leaf 68727329415269) (.fork (leaf 68727329415253) (leaf 64329148571733)))) (.fork (.fork (leaf 139104933028083) (leaf 136905641320661)) (.fork (leaf 136905641320629) (.fork (leaf 139104664576229) (leaf 139104664576213)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139104664576181) (leaf 134706483732693)) (.fork (leaf 134706483732661) (leaf 134706483601589))) (.fork (.fork (leaf 2023543) (leaf 66528440377447)) (.fork (leaf 66528440377431) (.fork (leaf 140204444672243) (leaf 136905775538407))))) (.fork (.fork (.fork (leaf 136905775538391) (leaf 136905775538359)) (.fork (leaf 140204310421735) (.fork (leaf 140204310421719) (leaf 140204310421687)))) (.fork (.fork (leaf 135805995376823) (leaf 135805995245751)) (.fork (leaf 2039929) (.fork (leaf 66528440295513) (leaf 70926621024313)))))) (.fork (.fork (.fork (.fork (leaf 66527500640313) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136904835801273) (leaf 9445854497302812360920))))) (.fork (.fork (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816)) (.fork (leaf 9187586568371679461560) (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672)))) (.fork (.fork (leaf 2056315) (leaf 68727732068459)) (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 67627683504187)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 67627683373115) (leaf 140204713140467)) (.fork (leaf 139105067229419) (leaf 139105067229403))) (.fork (.fork (leaf 140204578857195) (leaf 140204578857179)) (.fork (leaf 9372081034554964132026) (.fork (leaf 2072701) (leaf 70926889492573))))) (.fork (.fork (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 9445872513900345131228)) (.fork (leaf 140204578824383) (.fork (leaf 140203773386943) (leaf 9445881521099734106334)))))) (.fork (.fork (.fork (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230)) (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766))) (.fork (.fork (leaf 9408965512754617893054) (leaf 70926889590897)) (.fork (leaf 70926889590881) (.fork (leaf 70926889590849) (leaf 70926889525345))))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 70926889394241)) (.fork (leaf 70926621089889) (.fork (leaf 70926621089857) (leaf 70926620958785)))) (.fork (.fork (leaf 70926084087873) (leaf 3162371)) (.fork (leaf 3187075) (.fork (leaf 3195139) (leaf 3219847)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3260675) (leaf 3285391))) (.fork (.fork (leaf 3293443) (leaf 3326211)) (.fork (leaf 3350935) (.fork (leaf 3416479) (leaf 3449251))))) (.fork (.fork (.fork (leaf 3482023) (leaf 3514795)) (.fork (leaf 3547567) (.fork (leaf 3326217) (leaf 3178765)))) (.fork (.fork (leaf 3195149) (leaf 3244301)) (.fork (leaf 3326221) (.fork (leaf 3244303) (leaf 3326223)))))) (.fork (.fork (.fork (.fork (leaf 3457297) (leaf 3358995)) (.fork (leaf 3424531) (leaf 3522835))) (.fork (.fork (leaf 3178773) (leaf 3195157)) (.fork (leaf 3424537) (.fork (leaf 3490073) (leaf 3522841))))) (.fork (.fork (.fork (leaf 3195163) (leaf 3244315)) (.fork (leaf 3277083) (.fork (leaf 3326235) (leaf 3359007)))) (.fork (.fork (leaf 3473695) (leaf 3490079)) (.fork (leaf 3522847) (.fork (leaf 3309861) (leaf 3162407)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3211559) (leaf 3309863)) (.fork (leaf 3326247) (leaf 3375401))) (.fork (.fork (leaf 3408169) (leaf 3424553)) (.fork (leaf 3457321) (.fork (leaf 3522857) (leaf 3375405))))) (.fork (.fork (.fork (leaf 3391789) (leaf 3440941)) (.fork (leaf 3457325) (.fork (leaf 3522861) (leaf 3359023)))) (.fork (.fork (leaf 3408175) (leaf 3440943)) (.fork (leaf 3457327) (.fork (leaf 3522863) (leaf 3359031)))))) (.fork (.fork (.fork (.fork (leaf 3178809) (leaf 3211577)) (.fork (leaf 3309881) (leaf 3359035))) (.fork (.fork (leaf 3391803) (leaf 3440955)) (.fork (leaf 3473723) (.fork (leaf 3506491) (leaf 3522875))))) (.fork (.fork (.fork (leaf 3350935) (leaf 3375425)) (.fork (leaf 3408193) (.fork (leaf 3440961) (leaf 3473729)))) (.fork (.fork (leaf 3506497) (leaf 3522881)) (.fork (leaf 3547567) (.fork (leaf 3178821) (leaf 3195205)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3162439) (leaf 3211591)) (.fork (leaf 3227975) (leaf 3293511))) (.fork (.fork (leaf 3342663) (leaf 3162443)) (.fork (leaf 3195211) (.fork (leaf 3244363) (leaf 3260747))))) (.fork (.fork (.fork (leaf 3342667) (leaf 3178833)) (.fork (leaf 3211601) (.fork (leaf 3244369) (leaf 3391829)))) (.fork (.fork (leaf 3424597) (leaf 3473749)) (.fork (leaf 3359063) (.fork (leaf 3424599) (leaf 3490135)))))) (.fork (.fork (.fork (.fork (leaf 3178845) (leaf 3244381)) (.fork (leaf 3342685) (leaf 3211615))) (.fork (.fork (leaf 3244383) (leaf 3318163)) (.fork (leaf 3408225) (.fork (leaf 3440993) (leaf 3490145))))) (.fork (.fork (.fork (leaf 3514795) (leaf 3539297)) (.fork (leaf 3391845) (.fork (leaf 3424613) (leaf 3457381)))) (.fork (.fork (leaf 3539301) (leaf 3309929)) (.fork (leaf 3391851) (.fork (leaf 3457387) (leaf 3539307)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3211631) (leaf 3244399)) (.fork (leaf 3285391) (leaf 3309935))) (.fork (.fork (leaf 3342703) (leaf 3408241)) (.fork (leaf 3441009) (.fork (leaf 3457393) (leaf 3482023))))) (.fork (.fork (.fork (leaf 3252619) (leaf 3408249)) (.fork (leaf 3424633) (.fork (leaf 3449251) (leaf 3473785)))) (.fork (.fork (leaf 3506553) (leaf 3539321)) (.fork (leaf 3187075) (.fork (leaf 3219847) (leaf 3375485)))))) (.fork (.fork (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (leaf 3473789))) (.fork (.fork (leaf 3506557) (leaf 3539325)) (.fork (leaf 3383707) (.fork (leaf 67) (leaf 195))))) (.fork (.fork (.fork (leaf 1138695) (leaf 1105931)) (.fork (leaf 9663807495) (.fork (leaf 9664782352) (leaf 10200743943)))) (.fork (.fork (leaf 10201653272) (leaf 10603446279)) (.fork (leaf 10604306462) (.fork (leaf 11274616839) (leaf 11275395112)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 11677319175) (leaf 11678048302)) (.fork (leaf 12080021511) (leaf 12080701492))) (.fork (.fork (leaf 12885426183) (leaf 12886007872)) (.fork (leaf 647175) (.fork (leaf 1695751) (leaf 1695879))))) (.fork (.fork (.fork (leaf 14227767303) (leaf 14228185172)) (.fork (leaf 15033171975) (.fork (leaf 15033491552) (leaf 15301640199)))) (.fork (.fork (leaf 15301927012) (leaf 16107044871)) (.fork (leaf 16107233392) (.fork (leaf 16912449543) (leaf 16912539772)))))) (.fork (.fork (.fork (.fork (leaf 17046683655) (leaf 17046757502)) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 10603446283) (.fork (leaf 10604339230) (leaf 11274616843))))) (.fork (.fork (.fork (leaf 11275427880) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260)))) (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 1695755) (.fork (leaf 1695883) (leaf 14227767307)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 14228217940) (leaf 15033171979)) (.fork (leaf 15033524320) (leaf 15301640203))) (.fork (.fork (leaf 15301959780) (leaf 16107044875)) (.fork (leaf 16107266160) (.fork (leaf 16912449547) (leaf 16912572540))))) (.fork (.fork (.fork (leaf 17046683659) (leaf 17046790270)) (.fork (leaf 83572547584016) (.fork (leaf 86871082516496) (leaf 92368640737296)))) (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 105562780467216) (.fork (leaf 13892714512) (leaf 116557896908816)))))) (.fork (.fork (.fork (.fork (leaf 123154966773776) (leaf 125353990062096)) (.fork (leaf 131951059927056) (leaf 138548129792016))) (.fork (.fork (leaf 139647641436176) (leaf 86871619387416)) (.fork (leaf 92369177608216) (.fork (leaf 95667712540696) (leaf 98966247473176))))) (.fork (.fork (.fork (leaf 105563317338136) (leaf 10201194520)) (.fork (leaf 13892780056) (.fork (leaf 116558433779736) (leaf 123155503644696)))) (.fork (.fork (leaf 125354526933016) (leaf 131951596797976)) (.fork (leaf 138548666662936) (.fork (leaf 139648178307096) (leaf 92369580261406)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 95668115193886) (leaf 98966650126366)) (.fork (leaf 105563719991326) (leaf 10603847710))) (.fork (.fork (leaf 13892829214) (leaf 116558836432926)) (.fork (leaf 123155906297886) (.fork (leaf 125354929586206) (leaf 131951999451166))))) (.fork (.fork (.fork (leaf 138549069316126) (leaf 139648580960286)) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 105564391079976)))) (.fork (.fork (leaf 11274936360) (leaf 13892911144)) (.fork (leaf 116559507521576) (.fork (leaf 123156577386536) (leaf 125355600674856)))))) (.fork (.fork (.fork (.fork (leaf 131952670539816) (leaf 138549740404776)) (.fork (leaf 139649252048936) (leaf 98967723868206))) (.fork (.fork (leaf 105564793733166) (leaf 11677589550)) (.fork (leaf 13892960302) (.fork (leaf 116559910174766) (leaf 123156980039726))))) (.fork (.fork (.fork (leaf 125356003328046) (leaf 131953073193006)) (.fork (leaf 138550143057966) (.fork (leaf 139649654702126) (leaf 105565196386356)))) (.fork (.fork (leaf 12080242740) (leaf 13893009460)) (.fork (leaf 116560312827956) (.fork (leaf 123157382692916) (leaf 125356405981236)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131953475846196) (leaf 138550545711156)) (.fork (leaf 139650057355316) (leaf 12885549120))) (.fork (.fork (leaf 13893107776) (leaf 116561118134336)) (.fork (leaf 123158187999296) (.fork (leaf 125357211287616) (leaf 131954281152576))))) (.fork (.fork (.fork (leaf 138551351017536) (leaf 139650862661696)) (.fork (leaf 14227767375) (.fork (leaf 14228774996) (leaf 15033172047)))) (.fork (.fork (leaf 15034081376) (leaf 15301640271)) (.fork (leaf 15302516836) (.fork (leaf 16107044943) (leaf 16107823216)))))) (.fork (.fork (.fork (.fork (leaf 16912449615) (leaf 16913129596)) (.fork (leaf 17046683727) (leaf 17047347326))) (.fork (.fork (leaf 123159530176596) (leaf 125358553464916)) (.fork (leaf 131955623329876) (.fork (leaf 138552693194836) (leaf 139652204838996))))) (.fork (.fork (.fork (leaf 125359358771296) (leaf 131956428636256)) (.fork (leaf 138553498501216) (.fork (leaf 139653010145376) (leaf 131956697071716)))) (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 138554572243056) (.fork (leaf 139654083887216) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.upC 0 0 [4, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 11] (by decide)),⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [1, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 19, 35] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 35] (by decide)),⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [7, 21, 37] (by decide))⟩,⟨(m.upC 5 0 [1, 13, 21] (by decide)),⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),(m.upC 5 1 [7, 1, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 1 [7, 13, 37] (by decide)),(m.upC 5 1 [1, 13, 37] (by decide))⟩,⟨(m.sepC 6 (by decide)),⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(m.sepC 7 (by decide)),(m.upC 7 0 [6, 5, 15] (by decide))⟩,⟨(m.upC 7 0 [5, 3, 39] (by decide)),⟨(m.upC 7 0 [5, 15, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩,⟨(m.upC 8 0 [9, 10, 0] (by decide)),⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 1, 41] (by decide)),(m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))⟩,⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)),⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 13, 41] (by decide)),⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [13, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [13, 1, 41] (by decide)),⟨(m.upC 9 1 [13, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 0 [11, 14, 42] (by decide)),⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 42] (by decide)),⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩,⟨⟨(m.upC 11 0 [10, 9, 27] (by decide)),(m.upC 11 0 [10, 15, 43] (by decide))⟩,⟨(m.upC 11 0 [9, 15, 3] (by decide)),⟨(m.upC 11 0 [9, 15, 27] (by decide)),(m.upC 11 0 [9, 15, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 11 0 [15, 3, 43] (by decide)),(m.upC 11 0 [15, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),⟨(m.upC 11 1 [10, 9, 3] (by decide)),(m.upC 11 1 [10, 9, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 11 1 [10, 3, 43] (by decide)),(m.upC 11 1 [9, 3, 43] (by decide))⟩,⟨(m.upC 11 1 [3, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩,⟨(m.upC 12 0 [14, 8, 28] (by decide)),⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.upC 12 0 [8, 28, 44] (by decide))⟩⟩⟩,⟨⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 44] (by decide)),⟨(m.upC 12 1 [13, 8, 44] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩,⟨(m.upC 13 1 [12, 15, 29] (by decide)),(m.upC 13 1 [12, 9, 29] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [12, 29, 45] (by decide)),(m.upC 13 1 [15, 9, 29] (by decide))⟩,⟨(m.upC 13 1 [15, 5, 29] (by decide)),⟨(m.upC 13 1 [15, 29, 45] (by decide)),(m.upC 13 1 [9, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 13 1 [5, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),⟨(m.upC 14 0 [15, 12, 6] (by decide)),(m.upC 14 0 [15, 12, 30] (by decide))⟩⟩⟩,⟨⟨(m.upC 14 0 [12, 10, 6] (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩,⟨(m.upC 14 0 [12, 6, 46] (by decide)),⟨(m.upC 14 0 [10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [15, 10, 30] (by decide)),(m.upC 14 1 [15, 10, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 30, 46] (by decide)),⟨(m.upC 14 1 [12, 10, 30] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 11, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 11, 31] (by decide)),(m.upC 15 0 [13, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 31] (by decide)),⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 13, 11] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 7] (by decide)),⟨(m.upC 15 1 [14, 13, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [13, 11, 7] (by decide)),⟨(m.upC 15 1 [13, 11, 47] (by decide)),(m.upC 15 1 [13, 7, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [20, 0, 48] (by decide)),⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [16, 19, 21] (by decide)),(m.upC 17 0 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 1] (by decide)),⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [21, 1, 49] (by decide))⟩⟩⟩,⟨⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 49] (by decide)),⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.upC 18 0 [19, 16, 22] (by decide)),⟨(m.upC 18 0 [19, 16, 50] (by decide)),(m.upC 18 0 [19, 22, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)),(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩,⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 26, 50] (by decide)),⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩,⟨(m.sepC 19 (by decide)),(m.upC 19 0 [18, 17, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 0 [23, 3, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.upC 19 1 [18, 17, 23] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 27] (by decide)),⟨(m.upC 19 1 [18, 17, 3] (by decide)),(m.upC 19 1 [18, 17, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 19 1 [18, 23, 3] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩,⟨(m.upC 19 1 [18, 3, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 22, 52] (by decide)),⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 52] (by decide)),⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))⟩⟩⟩,⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩,⟨(m.upC 21 0 [20, 23, 53] (by decide)),⟨(m.upC 21 0 [20, 17, 53] (by decide)),(m.upC 21 0 [20, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩,⟨(m.upC 22 1 [18, 30, 6] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 19, 31] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 7, 55] (by decide)),⟨(m.upC 23 0 [21, 19, 31] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 55] (by decide)),⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 0 [19, 31, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [19, 31, 55] (by decide)),(m.upC 23 0 [19, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [31, 7, 55] (by decide)),⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩,⟨(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide)),(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))⟩⟩,⟨⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [26, 28, 56] (by decide)),⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 25 1 [27, 29, 17] (by decide)),(m.upC 25 1 [27, 29, 9] (by decide))⟩,⟨(m.upC 25 1 [27, 17, 9] (by decide)),⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.upC 25 1 [29, 17, 57] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.upC 26 1 [27, 30, 18] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩,⟨(m.sepC 27 (by decide)),⟨(m.upC 27 0 [26, 31, 59] (by decide)),(m.upC 27 0 [26, 19, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 0 [31, 19, 11] (by decide)),(m.upC 27 0 [31, 19, 59] (by decide))⟩,⟨(m.upC 27 0 [31, 11, 59] (by decide)),⟨(m.upC 27 0 [19, 11, 59] (by decide)),(m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 11] (by decide)),⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 1 [25, 13, 61] (by decide)),(m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),⟨(m.upC 30 0 [31, 28, 26] (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [28, 26, 22] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 14, 62] (by decide)),⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 31 0 [30, 27, 23] (by decide)),(m.upC 31 0 [27, 23, 15] (by decide))⟩,⟨(m.upC 31 0 [27, 15, 63] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 1] (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 1] (by decide)),⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩,⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 2] (by decide)),⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩,⟨⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 51] (by decide)),⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 43] (by decide)),⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩⟩,⟨⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [37, 52] (by decide))⟩,⟨(m.upC 36 0 [44, 52] (by decide)),⟨(m.upC 36 0 [52, 4] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 5] (by decide)),⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 53, 5] (by decide)),⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩,⟨⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.sepC 38 (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 46] (by decide)),⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩⟩⟩,⟨⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [35, 47, 55] (by decide)),⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩,⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 7] (by decide)),⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),(m.sepC 40 (by decide))⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 44, 56] (by decide)),⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩,⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.upC 41 0 [45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [43, 45, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩,⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [35, 59, 11] (by decide)),⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 59] (by decide)),⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [35, 59, 11] (by decide)),⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩,⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 45 1 [44, 47, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [44, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 13] (by decide)),⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [47, 37, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [47, 61, 13] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 13] (by decide)),⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 44, 14] (by decide)),⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 39, 15] (by decide))⟩,⟨(m.upC 47 0 [43, 39, 15] (by decide)),⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [46, 39, 15] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.sepC 48 (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 0 [50, 52, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 0 [52, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),⟨(m.sepC 49 (by decide)),(m.upC 49 0 [51, 53, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 49 0 [51, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 53, 17] (by decide)),⟨(m.upC 49 1 [51, 53, 33] (by decide)),(m.upC 49 1 [53, 57, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 49 1 [53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.sepC 50 (by decide)),⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 50 0 [48, 54, 34] (by decide)),(m.upC 50 0 [54, 58, 34] (by decide))⟩,⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [58, 34, 18] (by decide)),⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 59, 19] (by decide)),⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 35] (by decide)),⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 19] (by decide)),⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩,⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 0 [54, 48, 36] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩,⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 48, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [48, 36, 20] (by decide)),⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 49] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 21] (by decide)),⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [61, 37, 21] (by decide)),⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 54 0 [55, 52, 50] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 22] (by decide)),(m.upC 54 0 [52, 50, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 50] (by decide)),⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 50, 62] (by decide)),⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.sepC 55 (by decide)),⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 51, 39] (by decide)),(m.upC 55 1 [53, 51, 23] (by decide))⟩,⟨(m.upC 55 1 [53, 39, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩⟩,⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 25] (by decide)),⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩,⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 50] (by decide)),⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩,⟨(m.sepC 59 (by decide)),⟨(m.upC 59 0 [58, 51, 43] (by decide)),(m.upC 59 0 [63, 51, 27] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 59 0 [51, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),⟨(m.upC 59 1 [51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩,⟨(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide)),⟨(m.sepC 61 (by decide)),(m.upC 61 0 [63, 53, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.upC 62 1 [60, 54, 30] (by decide)),⟨(m.upC 62 1 [54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 47] (by decide)),⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 47] (by decide)),⟨(m.upC 63 0 [59, 55, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩,⟨(m.conC 0 (by decide)),⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.conC 11 (by decide)),⟨(m.bitC 3 5 (by decide)),(m.bitC 5 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 5 1 (by decide)),(m.bitC 5 2 (by decide))⟩,⟨(m.bitC 5 5 (by decide)),⟨(m.bitC 6 2 (by decide)),(m.bitC 6 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 8 0 (by decide))⟩,⟨(m.bitC 8 2 (by decide)),(m.bitC 8 5 (by decide))⟩⟩,⟨⟨(m.bitC 9 0 (by decide)),(m.bitC 9 1 (by decide))⟩,⟨(m.bitC 11 2 (by decide)),⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 12 1 (by decide)),(m.bitC 12 2 (by decide))⟩,⟨(m.bitC 12 3 (by decide)),⟨(m.bitC 12 5 (by decide)),(m.bitC 14 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 14 3 (by decide)),(m.bitC 14 4 (by decide))⟩,⟨(m.bitC 14 5 (by decide)),⟨(m.bitC 17 4 (by decide)),(m.bitC 18 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 18 1 (by decide)),(m.bitC 18 4 (by decide))⟩,⟨(m.bitC 18 5 (by decide)),(m.bitC 19 0 (by decide))⟩⟩,⟨⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩,⟨(m.bitC 19 3 (by decide)),⟨(m.bitC 19 5 (by decide)),(m.bitC 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩,⟨(m.bitC 21 3 (by decide)),⟨(m.bitC 21 5 (by decide)),(m.bitC 22 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 22 1 (by decide)),(m.bitC 22 2 (by decide))⟩,⟨(m.bitC 22 3 (by decide)),⟨(m.bitC 22 5 (by decide)),(m.bitC 26 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 27 0 (by decide)),(m.bitC 27 1 (by decide))⟩,⟨(m.bitC 27 4 (by decide)),(m.bitC 28 0 (by decide))⟩⟩,⟨⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩,⟨(m.bitC 28 3 (by decide)),⟨(m.bitC 28 4 (by decide)),(m.bitC 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩,⟨(m.bitC 31 1 (by decide)),⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩,⟨(m.conC 11 (by decide)),⟨(m.bitC 33 0 (by decide)),(m.bitC 33 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),(m.bitC 34 4 (by decide))⟩⟩,⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 39 0 (by decide))⟩,⟨(m.bitC 39 1 (by decide)),⟨(m.bitC 39 2 (by decide)),(m.bitC 41 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 41 3 (by decide))⟩,⟨(m.bitC 42 0 (by decide)),⟨(m.bitC 42 2 (by decide)),(m.bitC 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 45 0 (by decide)),(m.bitC 45 2 (by decide))⟩,⟨(m.bitC 45 5 (by decide)),(m.bitC 46 1 (by decide))⟩⟩,⟨⟨(m.bitC 46 2 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 47 1 (by decide)),⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 10 (by decide)),(m.bitC 47 5 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 49 5 (by decide)),(m.bitC 51 4 (by decide))⟩,⟨(m.bitC 52 1 (by decide)),⟨(m.bitC 52 3 (by decide)),(m.bitC 52 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 54 4 (by decide))⟩⟩,⟨⟨(m.bitC 54 5 (by decide)),(m.bitC 55 1 (by decide))⟩,⟨(m.bitC 55 2 (by decide)),⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 2 (by decide)),(m.bitC 59 1 (by decide))⟩,⟨(m.bitC 59 2 (by decide)),⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩,⟨(m.conC 0 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩,⟨⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.conC 6 (by decide)),⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩,⟨(m.pairC 2 0 7 0 (by decide)),⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩,⟨(m.pairC 2 1 14 0 (by decide)),⟨(m.pairC 2 0 19 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 25 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 31 0 (by decide)),(m.pairC 2 1 31 0 (by decide))⟩,⟨(m.pairC 2 0 38 0 (by decide)),⟨(m.pairC 2 0 38 1 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩,⟨(m.pairC 2 0 47 0 (by decide)),⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩,⟨(m.pairC 2 1 55 0 (by decide)),⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩,⟨(m.pairC 4 0 14 0 (by decide)),⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩,⟨(m.pairC 4 1 22 0 (by decide)),⟨(m.pairC 4 0 25 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 31 0 (by decide)),(m.pairC 4 1 31 0 (by decide))⟩,⟨(m.pairC 4 0 38 1 (by decide)),⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩,⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩,⟨(m.pairC 4 1 55 0 (by decide)),⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩,⟨(m.pairC 7 0 11 0 (by decide)),⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 19 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩,⟨(m.pairC 7 0 31 0 (by decide)),⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩,⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩,⟨(m.pairC 11 0 19 0 (by decide)),⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 31 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩,⟨(m.pairC 11 0 38 1 (by decide)),⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 19 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 25 0 (by decide))⟩,⟨(m.pairC 14 0 31 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩,⟨(m.pairC 14 0 47 0 (by decide)),⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩,⟨(m.pairC 19 0 22 0 (by decide)),⟨(m.pairC 19 0 25 0 (by decide)),(m.pairC 19 0 31 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 38 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩,⟨(m.pairC 19 0 41 0 (by decide)),⟨(m.pairC 19 0 47 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 19 0 55 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩,⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 31 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩,⟨(m.pairC 22 0 38 1 (by decide)),⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩,⟨(m.pairC 22 0 61 0 (by decide)),⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 25 0 31 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 25 0 38 0 (by decide)),(m.pairC 25 0 38 1 (by decide))⟩,⟨(m.pairC 25 0 41 0 (by decide)),⟨(m.pairC 25 0 47 0 (by decide)),(m.pairC 25 0 49 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 25 0 55 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩,⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 31 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 38 1 (by decide)),(m.pairC 31 0 41 0 (by decide))⟩,⟨(m.pairC 31 0 47 0 (by decide)),⟨(m.pairC 31 0 49 0 (by decide)),(m.pairC 31 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 61 0 (by decide)),(m.pairC 31 0 62 0 (by decide))⟩,⟨(m.pairC 38 0 41 0 (by decide)),⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩,⟨(m.pairC 38 1 49 0 (by decide)),⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 1 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩,⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩,⟨(m.pairC 41 0 55 0 (by decide)),⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩,⟨(m.pairC 47 0 61 0 (by decide)),⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 61 0 (by decide)),⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,9395605507,36243148804,37316890629,39464374278,43759341575,39464439816,43759407113,39464570890,43759538187,43759800332,28589718409230,151735020720143,46182978195472,81367350284305,151736094461970,151742536912915,362875617185812,433244361363477,362876690927638,362878838411287,433247582588952,433251877556249,50583172648988,59379802542109,332092513292318,464033908625439,340889143185440,464034445496353,393666775060514,464035519238179,85771840229412,94568470122533,367281180872742,376077273894951,376077810765864,499224186818601,27651248170,19596021803,23354118188,27649085485,55572729903,57720213552,62015180849,53959954482,57720410163,62015377460,62015639605,57718050870,62013018167,178140481753145,230917039886394,195734815412283,230919187501116,230921334984765,230917037920318,459649822396479,477242008440896,442056560644162,477244156055619,512428528144452,459649820430405,512430675628102,477242006474823,512426378563656,28725121097,28725579850,28722958411,398961164933269543421546573,55572861006,58794086479,63089053776,55033827409,63089512530,63086891091,34536232497912903700565,178141555494998,204530908565591,178141553659992,204529834561625,169343313154138,239718501879899,204529832726620,239714204815453,459650896138334,486039175204959,521223547293792,450852653797473,521227842523234,521223545458787,21745864805,25503961191,29798928489,21206896747,56109797485,59867893871,64162861169,55570829427,32174977212080062009460,477245766996085,490440443531382,477245765030007,490439906529400,472846644777081,490439904563322,543216462696571,208932176760956,204533591281789,208931637792894,490441517404287,486042931925120,490440980271233,34536448719079703908482,244119770468483,230925091967108,244119233466501,261713567125638,244119231500423,525629111111816,512434432610441,508035312357514,543220758188171,244120844341388,239722258862221,244120307208334,244120305373327,525630184984720,521231601340561,521231599505554,525629646016659,516831405510804,31947657365,33021399190,31410196631,31408623768,33021464729,31947067546,31946543259,31945494684,33020809373,33020285086,33019236511,26577834144,26576785569,22281818274,66311590051,67385331876,65774129317,65773605030,65772556455,67385397416,66311000233,66310475946,66309427371,67384742060,67384217773,67383169198,60941766831,60940718256,56645750961,302267762492004626020765874,274910391472307,266113224183988,266113223659701,274909317206198,274909316681911,257312835670200,556419732115641,547622564303034,547622563254459,556418657849532,556418657325245,556418656276670,538822176313535,538822175264960,538817880297665,266113761120450,266113760596163,560817778692292,547623101763781,547623101239494,547623100190919,560817241297096,560817240772809,560817239724234,543220758712523,543216463745228,274910928015565,274910927491278,274910926442703,270508584964304,270504289997009,560818852565202,556420268658899,556420268134612,560818315170005,560818314645718,218839483159155665702949081,30507002302834934255472677865918684,379611858025047785011482846,3723878398533908715133967536352,35421856273850892062949,290175846307156131593326823,35421892403824187412714,295012731564574974149791980,25962752021863400147132925538177261,394127675786517427570020592,25962752021863695240977312612389105,311907879299243541086212339,23909610725211147210996,2416152822,4026765560,6174249209,10469216506,36780085500,38390698238,40538181888,44833149186,3490025732,4026896646,7248122120,11543089418,37853958412,38390829326,41612054800,45907022098,129757137703187,129756063437076,129756062912789,402469848453398,398071264547095,398071264022808,402469311058201,402469310533914,391706724319651455163306267,31289353326164871090460,33650536567599693697309,394124871286943072905269534,33945864629959086248223,191337842970912,186939257491745,472847183614242,481643276636451,468448598135076,481643813507365,472846644646182,481642737668391,226526510551336,235322603573545,222127925072170,235323140444459,235322064605484,508035851194669,516831944216878,503637265715503,516832481087792,508035312226609,516831405248818,25962752060549764262585005237047604,25962752079897299832976133247766838,2357267556681259372349974155575,110874169657,86178107706,26714110299565811962172,2476177510334501902959153615165,37635807919851809476929,379619974628471217820340547,379620269776376397173166405,93181881081063554290827707446968378520659747344712,257527913381994995692802378,2079954478262363281442927645003,276870726549865660946780493,302264220284781516391551310,104431063375,111947911505,114094936402,29856974723800339790458176694391123,473913975381508598435877204,2476177510334555939557612818773,494455678061052546466845015,2535607095586705494856107430232,2297839181240535331792960917850,24339961177120203982164849943744859,3723878398829110705291095970140,295012731600610359648588126,2060145022143449308805405741407,2476152119350389026202514690400,116243075425,2416744296976998214624686018915,2416735832577565334771339530596,291385511383846930658562406,36750364204313750999400,295010370147117758516138346,278084965896596592349352300,33650536567599694778733,3268312835528038054057002471791,291386101679666085457367409,2416750342639168027681126224243,102286266740,113023684981,102284235126,110874038647,2436495720376259463441191375224,297423793991242605182685561,3733781919438559667069225144700,308311653576219430940381566,28042366043830084112768,229723062631056051436032385,30550979072081988686214,102284431751,3773395991840173693419877044616,696981374102783336584288512231770890441097,2525669716493522697844599230858,3119763651097492908273139454347,696979375635865440794415236090395668844940,478750269027835068952154509,484784271504135513069195665,102285480339,3819501137640591765,267200943162201960253231511,305886569966464981196738968,2535609512110016986025940717980,295004909280271238586569118,308304126367774272855937439,2525627403204806843238224007584,2198811231504886504404969623969,162185370026511246986551563982979010978,267199172274832460008264100,113022505381,2535609513438380717716632736166,37783417958417406103976,2466236504464184582819367489965,470287788290532664729211311,105505984944,8600633083084023788327799076557234,470277161668759962972721587,67797605706495997883648211980384342455,309522645683378482124132792,3119739471842978618173023195579,664302963572076130396118206641637491347900,299846663739403247293075901,102283776446,680645826161727554313344698854611398824384,1992894264339822927009259099388007521128900,2416744297419774144189433156037,309522645683402684265075142,83086648552810605844948581005076337096,24015571433298488652639064568369609,27009186215327559356874,105505788363,3763492480381354750471275680205,111948763598,37192869928888724754896,301056475002715806500065746,309522645611327497235796437,309522645683343295872209366,20771653702081897369456455469699549,25475914766627096899847914416869854,37783526058004213338592,102286004706,25475914823453546451572389402186211,111950074340,309522645737421677652578789,3525797111177821447951515521510,114095002087,4288292003014744089700254093801,295012731672674566863458794,2357267556681259363553881133547,15416443854578416448524870759256557,2535609513438380739706865816046,32616672055589132177905,46773449806549502104435078530350984275945695023606,2079960525695456527984223687159,2525695103050705262467712061945,1733320387077744279796490441211,34536232493505190302205,297430878405763610013012478,2535592586705838500459552739839]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 7942022463778695163773588186618138265554953693068704884829736886741827562118742605434873102665240099302153927124721693309795221655473020900879403609286813777682972758305941925874066036645048956541872473264750792466728072564005353057439327109650072492693611640657173706657978870121575300680627837973108710903479283313251743730623859753835040458403281120459276133159542184819201956618646334943580365477822366850062203277867262841063275293600510652119963600383812502190256223221390427967130175150782394307165724525667220965256738551310131333808027677713707959045443591938229842868670858629431826451960047648499994631113301815457340472016125732107152530256067919552021886138266426716634518571583347296250867349699001457797647367535838949599562418015180373583011879175096207165444128892474050624190151355837149302506781920053350604788631235937260902138748655155437459178656958413968515850149984520882503269311094009201008040007881846370665628356001428955064760453069530927886931262125663565964828933282469582956946286481498871777632456721695618524539756989614765336348027321780708910709364153794644403020348766713056962879797722912657304064174490305311935788216950335024357487557939256331908394295427609733132379753261067662624202939438828678388578492651676493935129336698598319295276807468280529911031797921466380895100212209644447737021135230914518395875510722718973644832794630542299715768338939122070419946193015545735081349515134843367559109899853576781918111209696706777696770210823060824440504408501903959812673883822016238065624357892382791000377628884753779378121082150765450950067028942408016768621076079362937000041303382959819816832717047170171619667753097699081190089368582212821400867324899386534826010666532970734438463085562809082681047467683720284975387772714101060490020662642941354757911892034398585572473464161954366121411766078259220386482066460739221611973534502185041184411396867330335178109581698459660868208649538355307811964568421933410377305774679819099916185620817695699813211381522136959814073179264901885704289711096747396554229799726153063989895682919212786675137980930742533133166955347585540400424622182634062653113859035892604552534383959418095948863699835868758763700347258733116417995977058693766219801573645952098520055134737918177365371979555521203457820602148945054287213059474653298573374851071416279409691674869623154265389517903341483475790794555067282895258625529190213651348255662851113461386835795597961000431768204332187372120453359747310607192068422964600828424109608651189087388847356511108568791995963615418478011198366215535057175870269342734680053686200973007060323698193440223846190019938260754904039413509846037372042396191136622697453641362911201603021189626173089545505897058237947452508460130722025427781181926616181506953303450931127135754044180915576527019107089217482945632471564740911809968319290404791270478884218647298182487126288316298280394563120775375090395911686320588928107916653472689448240534826165245332156228637049855127583258581451320660986349214383636702194094044538281202258141943401980101175027632704955951656049243176243722278558922403125019419770162191859330357338005959401911739777084907957174217542610421284589326059171608975646837655069991155462292505988749906061362939478463441496495461995933994678662974526633540859700428320233726603201186686765851541561052838167294588434489845021542342442359789354425232456680234497268430381118788357613479099218972623692118699830626378257681805886092260271553916348719548234389578268211973384357328708791063769835698238387479246944326757567183533548971739272299203444402234165239620093812579231219571033375100389094586604217412550020441465671438493145631731869644970063184963478040780411873000258389066832505706161726562334222149014625024744819940607534235421942017041066784899908522257971306779038845828873243526156153159701467316529722811673675956376130399822447855190338620606641479611175424056423851923745817549183157962841606226799909644449462845715516022065603100294078188291187938471789982220844813240555194526670132549070499622927765547052950774071799499591712059465956379600762046727327530233771491396321756985436759091283006278233041799616053396256804552369991630489342761067217987648681629809203702928335723427144441216885051914309076707870520706113488860891205473303812390570940123183491980955540058218153448631894106866966906936650081461338114)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2535592586705838537842948084224,2535609513438380695726400180737,2535609513438380695724521132546,25962752021863400147132925269676547,2436495720376259463441191571972,2466273982050450724810612576773,308303240906033336071000582,37634654943360616010248,114094805513,2535609513438380711117683921418,309522645683349892941976075,4209071094055505535069445362188,309521760131528172617110030,295011697718145550341771791,696981374102783336584288512231770889916945,37192671561568915329555,302266581756288516842918420,37192960000856571286039,309522645611314291016176152,37192671561571062813210,2476152119350389026202514788891,36602664210315653419549,25475914766627096899847910121706015,30830530399284500837764638853992993,70456386216624323759461067773664432681,115170382383,94768239152,2436495720376259463445487063606,3367340786149004507199608328759,116242420280,3773371812585659403319759999546,479948568225676996370371132,297423793991242607867564608,101210690113,479958604479581744309408323,400169500385016218778800708,70457359891139638563532955323616924231,110873776712,86177714761,115168023114,3763624253738522702411986768459,3733781910583005487027845075532,24339961177118433040683979348939341,25475914766627096899847914417197646,84567102032,3119741889989765757008772010577,308312981777792938081489490,24502240263406274219370601326875219,114097164884,37635771961429442105942,2047375332365407694500056957029573159162457,253228318989209752806616308309103350367,696981374102783355927101626065835537732192,2436488466673677722497690833505,696978715322273227601225813210044405650018,3723878398533908723922275439205,3723878398533908688737902826087,116242879080,2436495720376259463445486867061,30506011840789780536692826153063030,2436488466673677724694029636218,696979375635865440794415236090395400508028,2069166696128345225447508863902661367042713,2292419178002394448254877134422637060821661,213351479155282403686396023352931914399,3109780340941191465814249509563,295009779797226819544519399,3763492480381300654490599133928,3763492480381300689674971222763,30506011840789780536712618435154668,111947453183,3179160593728676871368181158657,162184964378319173067663356096038966063,162184964378319173067609205144074097456,113021063988,86177518389,3763492480381408776077034001214,36749337333016075899781,3109852885197285618142229107590,257527470516024240295744496,2476177510334501825987165656051,114094019572,113020539893,86176994294,110873252855,109799773176,251480184924657298249782265,2268127411667032521142139196410,2416716485041508486718147040251,1822468994867658184605565195260,93545338343163036518019894295559182132186598249470,24015571418791378817263514471896063]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 858945173512645449928782892579212021662001021674530839853396478896970363571872217358790322842925594580800930871109203887056691191012925110955362447235357246683802784157391429118793678193817414918881486521495612308120205389988307255573384685347893868019749830103388314719863976290859832205625369467845957991518181474046723186582940352835158406047319848300843298490967846703651557422183547613154010135392823938262986022116897284942968754926014645899668147484549456417641844739976563406555033829910269725938962917673784441043223996782660365063293047884877351204538573679063502773921820464365378130503899378876315000843810174980706864325698176417865987824320496056717405269464591274312681440821561649346347444256667596697693822919296552948526552554466349635219161339699485634675551321825647449314918328773874006336444541631747088465933787862672269975983970664864212196078042978248259697710283697227009290516661949190211700078543131065645584742763037522293948434147933346839574443811026157314045484031747206001535909133282390273122414511427112132494193732099696375649857384393043324141416434940888630411636932064350402415574639817306098464346361333609454688237614588686897615011805835062005596922036727359553574749573574625834755245283941479981814984921112477488384629878615275010695412767964002737157150124846832699913141231046498921185857282826164001692860165194226430675078969977108912680730445289335115240290585209452265111239076710736660500162023092796200871017884605640864481548638546379567036116851554933599242890030570054276800921772092930439190965088571718223848584662348371930288174094059411687931364450703583440406983282631921646863058310113539029467236117660018018769398180729999379268810217822184249703328309780139072141799313048512836038195772658601639291939619336992788164196536558325231934104782657928086091865362774771797862724834679601941800561276645645584885583260723250893778256976511570362064244077615170560653607122140917050519162336572828992040567477598979265849858224075092621048057299919443570216060914989888048799471702251161365180623994164085067134993347093633143219166109579422522489791762513966499462137047590905539324791326217221367976752676783603637608612295526982732116936753887202172502855506059488025373284616287668381059474829203615319931922772410044550003816791666451799973597962025052538305676079425828557147043517118513157279070700957579060206417804619263837902162972091949409998616840876555136156696560835268219504279282950601911024575571134668862067577681166105058468002580127227004234491001152500382877304927605233093659889289605040347493059951402890342822096306245787795966973390113129859871814528420915248777610636262493633791436772416410676187451638544455887075425702285099674355880048295984419537217907660171853813229075969092994507404684380181451944531190956879487320966545139244629149510639965522887692023841967807033604063331225569515108457120770068287313016391373034293106217870149490363207030363000208778559905371029143184890743614957879122738975206326239266842282801827538527087044809979036978992036288430785110199337698458976696763510063231400568318194049115655467242297665686993001102023426613516412707989483324660606268567926258540248)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [24015571418791378817272311907095552,24015403004543193405155310282773505,251480184924657299323393026,29856974723800044570495402229896195,2773151323824055724554484061189,116241765382,5397335743342004957008384139956039195459458055,67797605706496000835523644320311874571,28272869506508619188043894989909773845303298702349710953682499459721106446,305893801864919384413312016,34831632655246777521170,25475944477188039748974511996179475,111949288468,156867484428278604078075700368811660312,696981374102783355927101626065837685216282,83086648750900355681845256572353123356,489630011036498777707058210,3723878399124258614864468775973,2377056458551455663814051927081,32470161148251430589483,696973397761173752458366480077895551161390,2047375332365407684828060050179816663684145,454574999821002989960434739,379620269776376397172642869,37192743583977506772023,696981374102783361978372380764608531010617,116241962042,29938104371886057809117016161915969,696978714916565614411619260651752140182596,696978714916565619247766071659951260046419,2436495720376259463439580763220,19959772940113096557003625862894678,23909826915584906826840,297423793991242611088888921,28337117550869238256731,295011108088938300936131676,29856974733472189105270564448539741,33649779844097590301791,35420667275173707650145,23909718829193849738339,256314707179050564647130212,696981373615926245292694270235690526577765,383168100815253521239532163320635263188547134939370598,680641837828544597238070203575607013545064,34684040540910610682986,33059484033738884519020,16772098722737419833344466591986353492928369773,32321614270791040504943,2228543553260008572932294186096,30830530399283615339889356766090354,46773628239752292384026725968242051041035694511223,83086648750900355681845256565642007673,696970071039894946381681397786508253992058,25962752079892577412450068075025531,2436488466673677744489534002300,37191554706249824998526,34240472037204135482496,3773395996563116707419159270529,221258367996216803391902850,32026394321216353145988,37486702611429177889926,470287197922664710911759496,30830530399283172113628429471356041,459410703171527897864082571,25962752089563983969367099325060238,276872350151616307126080656,3723878398533872701722326570129,25962752089563983969367098519753874,210648890653721316754821061724548506834244002461789996753862464678,680637185043761743939122031412482794525863,30506011840789780536690616122512555,1125473186451626877995780006771354576774523099680019638,304684728561435151883965623,33060384698677232178361,696981374021673530597014684712649983562941,85080734133499024581135963212106470597,696981374021653709050014171005858062931142,25962752021863695313052502594983111,421299188261089483122634673634331122336549008641274564283679020232,421297379940832281931180846376662915620235187291365833902269043914,421300192818097400401649587479398785943295155483718417355390751947,421297380676519947168667389045737188908740741628479297467928974540,51428123617904954418597550096655248130851216162550719735829710,51428270737476877543927952497969854560532843561506449361638607,51427657640486404531012866335281158702562124465431030936278224,421294166408064674394790149031378998399504134482067219757875500241,421297581396640935996553683619101958968576014131102410219911025874,421295371464463322899212364179119705841954096425969571337113867475,3451289533659169639220062211610120682670896563629955587104749835261144,421299188530832643557857142234763108755275297440739160466161833177,421297581396596030627862035813885687530812272073257118823815222492,391706724409732243803739357,421299188261089490795652106777150139518593651969834896035774108895,3763492480381408751883483223265,3644650234838908650420291540195,85080409446555291025279223808734008548,85080734133499024581226037403677136110,32174472690159508329711,33945143970446965806320,34535655966783267247345,27451890065298370401522,34535655962384952005875,29517817271173190391028,31583672463447323907317,29517529023204852634870,29517817253581004346615,232141651671581512439567608,406215605132538870822868217,340930363327552033328272634,442485446296811935570007291,319167042423459685991585020,324003335781555780356019453,442485446314837330271343870,355439244338615427194230015,355439244482743809409619200,355439244482730615270085889,423142632912737698654917890,423142632894712303955416323,406213243949297436000261381,297422908529495076428682502,308303240906033340366492935,279289906697023172663088392,3451269786600415295151491611633104532476833736039781238985534756787476,297423793973223807016080662,3723878398533908730530352502039,30911660032861337989466484223644952,35049271596843900279592537636476185,493256788495342665231176986,493257378863210619048629531,4278468280955347790035913348380,4090253029095270880087980479774,4090296556919147956344774661408,4209143638755366494641562391842,115168220451,4248752881947676631531862562085,4129915476241102157048018441511,113023030568,4169481191609535217681524430122,4169524719433412293938318611756,116242486573,4288323435380931724071840355631,105503954224,105504216369,105504412978,475112864947218479671547188,475123491568991181428036918,484794898125908214825686328,489619974782594029768021306,109799380283,109798790460,109798921533,109798987070,51427755732175102862551888878333894130720982788662089064289599,51427755732175102862551888878333814902558468524324495520339264,51427755732175102862551888878333676253274068561733706818426177,51427755732175102862551888878820691768249251444921221481141570,51427755732175102862551888878333606922578237453227402780316995,51427755732175102862551888878333755481436582826071300362376516,51427755732175102862551888878333775288477211392155698748364101,51427755732175102862551888879469728875566104898487533522294086,51427755732175102862551888878333606922578237453227402780185927,421296174957978442650025073691976036976035578154535128722767287624,51428246178643781390010470841435177928692911290149075527570763,421296174957978442650025073691310368292843730331221179935559783756,51427755732175102862551888880199895621297565033749634568590669,421296175105139923132734704890470600341296559715098833212254098766,421297380553872403913983578699375380557297923107525671291079529807,421299790960938792399396891642513892301205334517640762674944316752,51427755732175102862551888878333606922578827767067555038401873,421296174957978442650025073691311017329951047184674746247601198418,30255578934535570724179,34682797512225863112020,4863953572553266519,4863988756925355354,6277676490278620856236630154866035677474984272145868559709,6277676490278620769123678554422597183027770820825999381856,309522645737428285192541538,32470161148247404025188,3451284597949457225024803576777831097728721313316307256513723960300904,1198451700629332496592531133804,2505885652097600298778958632301,4169536812676645655879899420014,295011403236843491831715183,19797969280834683930489893802906993,2416677798529620899475105158515,276876482852898319552910708,295012731564541987458782581,19797969280834683930549271726265718,35420883269812655396216,4169536812676645587701587547513,421287737822105289148925970844786300305048076311314925345245140349,24795342688717003560322,98525484422,295012731618624756815861127,2416750342639167902335458448776,3451292824065805150597255072351691477288264786815939238669730396411273,421291755240793684806675697080808263352284517471674078462599402891,308303093296032159240263055,388084079742198385351595408,302264220284781501363099025,2060145022143449308805405611410,3819512132756706710,2416735833167861145145346495895,2525695107773648276458404779416,1043089252366048525254195486054836422750875648357392073706077828332196433125410574580418254234,2416739461273719756116578145691,162184964378319168934655794120283395487,26043881732822558899625518589285792,20447046011897116604632826269275554,308312981777792936201655715,3763492480381300689674971223460,231610021363185309610731983870291735069597100745792027419224955637279951951269,25680461966938727683495,3773396000105323926129932506536,504140958497269177328211369,231611126141432219679491676582359832986851976862641341037374043031413332546986,28272842546561550253799293432865948991612919773125588800618661558709818797,421297581494720652073472207884939087038626398684664282285103027631,286545674791597047582168497,249913038346299138246847887147439756724,2436538038388332704989446870453,167502525477800362327216208234809529784,28272707715560011687842735539907947904360418997441274493870416454015686074,295011698492852656843920828,460619628919076135833966013,696981374102832883205835612903788915725760,302267467019816075650635202,4169536812676645655884195435971,2416739461273719753907621893574,27156778182317086840264,51428270749450960458580040106812634491457036058505305493247434,15543241090885557458686645149376840250774761226865822285195473192273220241655174960588,37635879973039207880142,2436525944407211570107343934927,3733781919438559667073521161680,2416739461273719729718365951441,295012731564508993519982034,2436488466673677744489534297555,34978377824552296486356,290175256731989884867220951,28337333651061303842264,1388519560130853821529954436256943968490969,160190797717480926928280161294508758493,696981374102783355927101626065837685741022,16950613574683404086865992612748328347095569887,2535592586705838537851002164704,625367261009063525255533205211560501327004936663739599424392992231,67134046473138351511050577483606922729,28272990834496144005334592356947630413853836237954899340051081679773013485,3723869935315049452601081599475,1137536431269122218452498237037195407227462534208558581,28883300214535773545715035251447286,10170294133399294109311005329425288599973434872,2535609509748563515426315703801,212794558696989165732795898,2535573241531253212169137591803,2238416850724273468736130881020,3723878398533656513547049145853,2416720116099134432634810799614,2387020430027524740010880538111]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 14040232512663621058588818489233232305389313545485430548421551170818415545656256625173436208777126472720146639990973733171479026377391736632715573636205656469820822457624781801915953140136925009212729917306493525967320918550459927488862635392877348626295156263623262312036578193287467807035627398044942542592344537358065857570838749216950848127097495788053105948548958454476906345749748075525188712611974976945654597262010097857632672649846808784075778702974759804598493967505841228883351239881305281316896958941803370021136888374761760180517541629084352874994735891793373569071142061789869611193721230913579362116115264761481632691476460417705068019261038989967112153571419923196829333396001668417897272316019629948177843666307633034723066420464558770440310000085886162066643567453882807447562209823289335051792129806091986424083972160198901712867789976480910103908507208067520877173851052460626552933675709182152065291208161399819706961273322122333849840689130535527827737917829242225651881252709752176713828552933110006498328126302497612767053977541125037287250639031434713270584834391128661334085656964819603423369392143675281360070594932781555506514926925796745103850300454962149709951313975353560123398049488426636294186879806039499017211916103283551442586944585798167880065144639855907662666990536559692943161247296293827652199985674106026249334814870311317939478493087476635556071284466120559103390444608314696088286129247360677750988675603292051037655595869693738092795800452617568563993850730695603922900697842841943372540308098338356489830079266659301939603908821302101115234311881106400778451106214667045829000065009068826668841350908488127664315793656612924633909888843104166649086149923406444925464610227620533053830466078351836800441100074965694935504479015913843578483222609409136666346628415898242331203338842396747196216327881526646499769739616764951590794581694476621994550471791299452178503608111530769343341015772568700319337750522396224266729633316803004564827791972124331025601882776318499548415392347432982966409905596560644069816830385406246574581116547626126168145307185041058504454988253176116643558362795058545350173689195687508807902380467048579060293084272045158196990898205524336967060712286005438448233230228140748798477157002836373274714987189174342104359702222652104641277667368515888082525206327042907773375097137134486583201727238991028066779048917389412913463872165234480243140974545097241572140997935346292354755499468321682400067250918837417893957781026684796650048922949292293967856860079377949311437138576127616123305833739777933510707657248294201101139642624952563797122278228883969606297447996266320453582516258141108310785027264151849963594407642689279799065717084099064594604361967980613146244881659385296234636886590302085857220930282092897269725237324458927949864712661925668259903892596172402731634525839992078854623823973166797051384702666115294576154821804411392419758280104232260639873932108593487922297714638488267682423436744850067803363029344740178956056165633281378357550427240391493679559437488672058846971952870102183532514277389968788169983797444759377375815253752798274350451841090859862048209628476464492832866394529395337791715609120126641690681006462061658086720603178260518713353116313629490374131713545106253785785470944620611162710122128399652884303625022331201881847531691509867299022606211641649990843909721697315855425789665247929027781580444460702266064413276809165231556662267094926247521576805911484185093524808630786662954146112907605835208899327628654648764460025722148883079628140068454748884531203900263074996757576748122917044891584165869825353513722020912891821297177831374101254183883434719723458226556747402999382532443577079618041061233280122012273190986253314549265675298286757896868658386878351590485165318420371801701629327277192077009210980346169718292077454036272)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [24015571418791378763220315990955521,71783180135054858235495241966531974661,2416745504574418062178744145414,304682365432396758633715207,30830530399283615123716574652306953,2387020434898185801986774013450,29856974723800044570495395517994507,2387020430027524740010880669196,279289906678997778231399950,680636517184281176642360187802761217316368,421294166408073653860849910098908441839116343324939985807419545105,6277676490278620888917694273122931063167323095537437546007,163513705180270131314024230653755332120,3921925832277013384419533461019,36306615475246240863773,51427829339857761459234773240091907604548002679059089158739487,299847992103104139846981152,305890702469599640033039905,421297581200421635620261993490824108435200327359513675396269119010,304674986644565520563869219,19148892559436573398894741836928548,2268127411667122595333709862437,19148892559436573344743789872059942,1125473186273193690495435806302118689965776031868655146,9612937585880030404177053209725538007038655396531092526642,83086567542033778560863185592665511478,25962752021863400093065538874381879,309522645611320897482626618,291384773153545293903959612,5709671415985143864994263313957217326492718653,421295974360472057022169606916859136630589962118664032211229382207,2436553755900015493231129433664,295011108088942715088803394,2297837972314715717163786212931,2228552016921805903403476981317,421294166408064666356397306556499108993924862845234870793794917958,2228535091960079097015898347082,309522645467177120492656203,309522645611320900167079500,27585275530803593029029814809531982,28272761586082584618505363455853395863293745842532422534109754741939934801,2238416850724183394544560215634,37045314008291889780308,2436495720228595432264582239829,28337495925805704812119,421297581494720652073472207884939086830646419043907025344621090393,2297896001934901052658784933466,272041074704264614342399581,295012731672674566862411358,2535592584787124932802786137695,508976661703661302822213216,32911838036754411624033,2297847644754416414112553899619,2416724951802412882353000191588,2337507670653596706381431477862,1393966071032226643761998914712220319422062,309522645467177110828193392,303472260534549017392715380,1350403942564537833399225782042702287705717,276876482852898336196400758,259945322155253498645157495,36455018197933184128634,6277841117842580806899276605085684769285660283033569629820,34831632655242214119038,2436495720228595419067758450303,28272869493342773967780495594731787553280769245097610698100712731462506118,230931840426270136929818248,28189921929233952085642,297428959638095568348845709,2357267556533577324573147829902,25962752021863400093072131648689807,29518339723916216669840,170160494612241415298551199362852591252,295010370201167567220512405,309522645467170511610943126,25962752060549764262578405214033560,276876482834883922386097819,696981374102832883206426034821534257518236,696981374102832883207163850541287111136926,696978715322273238481558189741706977777312,3109856503562993133419739551393,2228552017806835285577062618786,290168320341799025710208676,27156489905753658496679,290166990302589734903617192,2535609509748473419229479868073,168822178809387606603971444087015478955,1990819170132204683243821602476,37192905966481298560686,231609579934498555019755888675933097196283216224064813794747044455570199713457,2416720116099134423836301366962,2268172147088005049414071228086,259947093583189105867265720,2476177510334664067738701993657,276876482852898333780481722,3836152894397205858900489783390719197829011131,2931643911904662260353253775036,2357324384901914691888170342077,304684728399065841694840515,25475944474770040373656479777920708,231610021646307533337053011085664764568983100858328100377243738784711367366342,19311171596153290128352630305920713,2991065034675804242282220558026,231609800642101945648468567723298648909593781845587819850542923517750932838093,35421784130496021436111,4209143638755366494642367698640,34481304692310739782954165007095505,28883300220580402643788181124978386,229723062631075845329589971,36602375944750834128597,34093618750726335108823,51426725808362462321921194682756430372384683274626398294546136,2436487257009826217531498338010,421294166408064673298663921033201809746740509944854955015926093531,10170294131405127547544232321971071191595914972,3773395991840137655824617051869,696981372966780223431342817348940668376800,696981373615975756849193685345395262068450,3423140386208716518,309521759915285021760067304,3763488853161210035830299432682,85080571794990405781694210867874371311,10323273131373531958878941419881065943535282471914682128118,421295371660634724751459152805694049903343283719665200376007005943,73112570400034631188710815706995169017,421299188530856596839076014207768644192567723627791822051639465723,309521759573011450078992124,222466703393909317098968830,34241282748907394602753,5709671416650001251754816520731342320740636419,2535609513438380730910772795140,25714074061439761269118496059261031098149913641428304913438476,276870726549892051369924366,421300393979502268076687688555675662863230447888088065066901903119,309520579431856254428026641,10142413177601617588666006243120917,30506011840789780536712614946051862,30506011840789780536712617361970967,35273525729731649312536,80427462424200768616662332784906344218,1393961417436008766705761641601685162563355,631635859755516942799583184777927449515807,2387036148129485328603557599008,24339485793635942417332290862618402,28558900518836120726619945607927587,25962752060549764298615998326019877,2228539924121366487609947461414,421287737822105284764198040511056660311251394881940800628390795048,217632328424945755207800618,308303093296051953671116587,2535609513438380704522493204268,276876482852898334854223661,2416735833167915194939288622894,2535609513438380717724418381615,308303093242002159461766960,309521760131583148199024435,231611678348552994231629620959056197340738082323017131747370658012024356116277,2535609512847994848568916416310,309521760131563356989200184,36306507388855183972154,19554233678300153756698561294374715,3819512132757788477,2535592584787124941598610724671,28272707708975984786002587267800587334782235972410560596535402931156326209,421299188604293654296368522513379081334105323128869634110504998730,302264220284781517201020747,421300193161385380657452698574337852676161995949123546665151010638,2228552017807249618943145875279,2941424122671004531685369845587,421299188334640289618137577775978028693414794276250901616650524501,2436525943521749829172438275926,302267762492004611255801687,35049241881443712377145271124760408,275661653210286653181663066,2228552016921805903403476588380,1272149491666300458289085926913464087531104615779211105,170161387176995477069626962895728023397,1897368295681047502979234705975328608205601579788314686391855449745784576786470761,30830500685096632955841576960923498,36158464879360094443372,36159653829664943249262,295010370201167567222085487,3451231931959925793172540240301082619660071792488772939359257932240753,3451282953047354484981022854248315407520610962628672018596615268243316,309521760131528181208061813,257528356446190115056555894,16414045439516299805913073099222574590314289019,85080734133502650030519307984113538940,3723878398533872664338930374526,37783490022612004640641,67797524626382444011397843746247808899,421299991999890700417128437276423657692449193321748303092890638213,3451291178360527723362315790807056493427139483335918044624191338485640,25962752021863400147132925269546889,25962128094038823589387852846208907,3723878398533818623342425708428,247858867972308196580267919,383169562539881979214369774700025911154196340841584532,421297581298507336546385387816074332467573245119627922255010764701,83086567591557424023488692388686501790,51025457184923796429302852597200845211939542877887904200693678,5709671415985387303407765154379866679721367472,2436545286334863663240038782944,3451291179766157087523379758924576830745235530596939164708359806293987,1897360154601953151847690584270735412709412695140593778721331244972740200992511972,1774681917084212747671858297597141564525973524165960040057345089406592886402618775988759042441862581973605558303359205621405977057279]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 87655251021688000472784966572853186808642281902431079086275511499084296004904925195752331217725487115932726546289246340259762510211849621831429069564666402078197592021533374256506238638452320850692658524357935371543744716782644906736902736560649899471563146698051927034078690018575827844219499194555828195500482144010085532640550196639417115150935871039090510085121938457896665853136952438065861844596884684706230225432959751191897956199011899773274470784172108919753019136801964028905361115620629686161672491987037170569056800067354417898091584472101014295977054538003928441420264059179494202061162744770959933997039877135218104663320918818682346985023658252553546472405839963414798065198108919233700733795263943045493173767837841123603471537667785482159008271469935790499722439612582371252681954079027879661639500462689753489193442549802681569625302431211513694292725118204474227570322512589797245213307436871616783982099555887831793345700656454427764479577092396205048738718589123014517683805743605095491732120001676190542946434929870312056765106269244140775991042936556861102295811130891737045761741997223509402434632458330122732654361801964479327518037300713203319577169022812489130476887071420913711889435957058903033701834954201094936814061307688098143062993726568202168843003871587373599380775934820028666789765315055912505396404529811029754963228628545986749185459926167240360101157024159677369091637031481177329176944584784865587389438420641329279746649785347156832266096641524313481284663374628266320700830593920823646891733869200189825416169287221305951270933981647723604224749469395563114930802965043562051153942946777795046757907408177017651265182392596297515686328452268514265674550919098674914504822701721562587741400936112471069971639942435015086518316471251315483270858009495778302107307199284163460051167483861193951112599687158073034602548507152121770012705584986165647535991768340530542563767064197960793378279761622501832502340671635747539053572657568992090470801312675074260787433681570961925450059000209154180099886306048926136820529154343810840449731424541169541816713608791771453597330504745700327894034637690441990932268278415369135240986434871662956248517856020525625950222717236835048018376579361987890309757204896852700810917706985473677922906518048002849931890741180463558401551736603297258912440368593288055240178675184789456521377165427360021039751505857219939085303829198886890732998575949859702815622858190511476923831830117196462285526770111845590869300504328560887550119540216984197267573274284877415359370971811724430198416127820441696389127146263355249743046412838346806433323150536362437822694649509739428252683661179255087266434160552465261154130724352966702888434891982963726371879038994665085015725795520544983785382911590786474793182136992733826235678926194340986755732045021562567102298257230589989260612955505370772090514938332824373551891251976979364900764382898350595362240999174666164852453826816618042968425945237312882390736558111385467423278703994073484475552107961050372106872554204595374694401114955002687248313195932483528193523884761050181371368113600175043757634801559258559437003098574684832851265557449805263433785579736771959099012815336845511310970124791697331618088481134441543066771011026786590542326203680670182506554004573325618542360514738896915390128810169249934027795129330020268641641078644788157771821581727618561329186504034066976127029251457258702407950856750324016031613777844205577597637076347605294995390106066012741246011113335722661858119477297529880102394735527860242114183351258945137211061583870453032411866580290620269700462759741446980665605765761661532423344130)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [34387757689040325974126,24501794604991983818438259325311088,3179184781248305345582339823730,25475914764209097524529881393633399,478752777568851908727478395,3723878398533602450560311924860,281709381649664939238496382,2069166696128345225447508863867476994955396,307104349142302925967628431,2386999878141017369512365136131,51428246109791707835477941860463922289717892684950283629271306,2139403405589468602703200950539,15543196623104787459696941991245075822625868016653584786194095977853089028628226152718,1260165177169609706096111527340017896493736958324054288,223678285904736399758465298,3644650234838800546445638768916,421287737822105291341490637260626933346500249170216584965193242932,28272707720497329245667270277032395906549032478574841136565088674418956598,2060175245436675758910058469687,2268149173217337386396398393656,243021246520722781740603706,2047364698541441415172483304642159219185980,30506011840789780536712614140746045,28189921856644709292350,1822468997523502790700264855873,1822468997523502718130885728580,124241020251881724878482384709882280823702773995848,26287240907278158120146515670473033,3723878398533818590357076351309,3723878398533872664346716019023,3644784427818549221708359276890,162184396411408589521477366148541585756,10142403264407387631143408124041568,5575845161403293147163547733858048023548696934,3723878398829110637112784099687,7871280267449789856007372871655675215401277273796887386478,824296065656225130157131416905068445213815153355130623907978580511277882135218232319216620677449781778809,20284826335851861729320266833140090,231612009551412225301814266406881957103475160872273573989600244652703417670061,419651874157373937488389042063125870156443561946967389133685430751,93181434783014077774576940480996349092556887071202,2816177606894496794046356882979039354922660191517403448834944015400586392606284274,26289858465787369815901264609290911893242432642345286750168312638127821494786038372863]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 846626228842191510624805829900888440318587661722739964727220379683306581225666925771094310129569640471731744507621930099873676345888877793204463350793546294838647536647744210306486397577781026590153870565451411743820978940314120396418811475291812406141420359787886164639507353398359225312670330738064088497661418825261841238413110744069541708103355935899729586366973881733020421864033368123600177710561534759074284155049609825752768604358092214604929924334628841071831856974320641977102381273771115125908747708517980959300703382092771085395382760810204459412101378490223486091255939655037085706560138564177056797965037549166937307150807512854748127666256081994982069419231194721337430887400170744891587032502556527235766086307478844467443823368954030779662245353108741889526235500294674005551448846055009575670022987078388388374275422467479258143490667850306391702764813562867628503891734988799266225201980202345562469318017500696180071270934478954850285472482603925269529216089654959416026305917580845624315116595122175995840144618762756146816012523985064770718971381363805802418316666033268820307357120318204185320426803457585279630193672598739495120330160496848692576391383521879417641772586331366157885724817530996773783265826594489305228063525479974291235101412622298639245554795065509493406328280073777738933787524537153423093817814624221162160685815067628474149401640643627495908419440977484956062514789945050938629457483543384703906352728393882244330849334681762118680362666500243129129691713799486064964461036531792895513240939861300819714756950753242845853748565396229303761013689269332035388835392673274140914528748821896844421872617772907486600897543048177541739459245265400528763166490893627579282910148711156919668823360938579956537727001188898784863645568802606900944224987566100785141168857168438684690445000795752049655522310519468064281507529650356984722780554425393951326996357370788508509582250533882212128469780524197031690211106053719586668825110993774668247000043723359639844357621780163692455728709887439911689777976100447608403547730509586680150665277238149953035539765624296393571213718954548125849970727563623180953733111032789315377726304826185735816856820883966926907058088393212799592196738267324895802007994592689133136048060448540509398018000561437274826999037040218575111678945732392471348325476352308328353724660400480714554612009754454275976048753565296176368305384533665748296364661562444513993730471729270007160761711814952061185484295268239069256966028715517493664453040773574517906800693285416282121105751451651893267326177236404737995664510376162158842138131278291761738718741440261899409888856680775373425416140034673893967800271370075708151901487416393603985659817532731119214264200063820127026110403223341027801573361474677226203609580564720951310816878285231957043007757849455548555729009300866957594985297797540730925835907210612914983181713803164161705691217030495801006083376862044409995979825253860064)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [231612009551412225301814266416381806949106823963090091545129174873913003121197,4169536812676051048777758054958,37634654943364911503919,231612009551412225301814266406881957103475160872273573989600244652703149234757,85080734133492976262689068728862939722,213351479155282402505389974711704525391,25475914764209097524518883861437012,307095494705147545384426069,3882326258719940343936451811927,37192960029470452226649,2297888753102746234897924627035,37635663597914204379741,37192671700111676971616,37192671700111677233764,307104350277216630478772839,232137076789023220387846762,3549205980934085228,766317930942214463312811629166735111385195268571306605,3927605124642085486,35421856179289668885105,421287737822105291706553836178520084350596790975355254812712540788,37783417916627104864885,37783417958408547637878,421300393734395782873120318048577860534492900976719009394214738552,27451944108493899012730,421287737822105284764197991507072753706650366473737812803067484795,47815762257045511871100,3451278015931227928228013543886344162077596679102627498389715153230461,3763492480381030368143943834238,276876482798848542256011903,295004614078322860752018048,297430878387744801109088897,276871021877967608932833922,291385954105702490733386373,2535609513881102575493447621254,309522645521233511772428935,259946208121428378947197578,279289021235282238562310795,308311652477198167364377230,291384329711228145885452945,421299188530796725693618103410492433727626793356145622236557384342,302264662988605082016062103,454574999820965605759785624,10385831803403870950985435832425113,2436495720228649453464509323930,10142403264408715292311354164419227,2337507670653596717376547756700,2931588307957733810748174932637,10142403264408715382385545735084702,3367343204443599790203704842911,4209143639198070324804252408480,3525793483957514632296224037537,3723869935610413561351290264226,2971128636475674098945734384291,3451258266662271636433992953739306140855011708299605787701205381061284,3723878398533908750318340184741,2990941722028486155076035451558,3763488853161210071018967538343,10385752507535460148077245159086762,4090256657200985375872209492653,170161873905238239389367442871516469934,10142403264408420234480365308222127,20608176124192823071773857920719536,28272680742444085162166573208410479603221897197938059769823917476714814129,19960169089388443691848181800868530,85080409535713575534448336886492699315,249923746626636680276808676727407647412,85080409535713576568276696927619390133,83086648750910034172654521025814076086,80427868191265308566993721445680716471,85080734143412215417198796830121138872,249922448552422045979533735536020298425,2047375332365407684828060050250197219023546,127330231001700433194059708129460317089804136815225328784080992761116007217518817127602875,138859427645156520807110493202168964544589030628028,3723878398533908723924691360446,5709671416650406791040807536877792238129650368,2228535088418015971499210840770,138255939153299035482877715916137831107,308312981777799533271423684,2535609513881102575485661977286,307104351141907758932073160,28272707720491302467874528768992427127006011526612175454984098292581178061,24340129601038762807410173771127502,275663423323072194105744079,421295170842410073142460504277754701707284590477858381257548143312,35420775183421598505681,2228535090779487476296339364562,430393531643407235837729492,19797890041790804217986280237177559,2476177510334213606610425715417,35421207768704862427874,274453169950472785764129508,1350389322679107626046644106750268573063916,296213834703536110908840686,231611125993116308695633617951807456494896605524818652516607583508915027352305,51427731209248909016327324327313547298757914454692918682098418,28272478506642378546932344174470211356999588368252045290999325702403562228,2079954478262417324638456093429,253901135869125508853242615,2525695107773648283055474547448,2525695110135119790055116446457,309522645611314299606604538,217629080951312053723339515,2535609513438380704520614157052,231612340781377869016019861569253980493833891471120841359572203376191754115839,285340734711847580704873216,308308849382854663074552584,309522645611292308568742665,3763492480381246611295070231306,2436525943521749829174854392587,2387025266911683102404143880972,276871169560024181851691789,2505885649293406934004113480462,150218342226820857967099706199779580687,160191284663678515975019082395018631953,17201464286141474253042658635291410,33650104048291151485715,232140323415929613855628052,32322569069099636366101,217631442134553488545946390,33059411971728812841755,28558900518836120726630953609337628,22433835080338885352222,3179155757435102593695609920288,3451189148238686528708001597821878770821083210028669613114629941533475,290175847027835426066930470,22433835009961551174440,270825949751560991858006826,23319422911065019685676,163512407106055497606972960848680131373,28272357186882376344512386700467653502463331922988424627772135321443408686,308312981777786339131890479,231610794790204416055389588978552827829176416462866608132335224322352529972024,291385954105731089848113979,2416716485041508486718147173180,2832519253416520878227651763006,24339961183164980852353369560456000,28272909915159613288882005290121652024753805871256674912135583713132452678,2535609513438380717723344640839,696981374102783361971730724138983559174985,2436488466673677731293783857994,297422760703314519340653388,1822452069906255648387078724430,28272909954654937472508595780601476041662237103305168332769546284140239696,494463942418609938515958609,279289021235262444668558163,299847992103141523242326868,28272990841080372240272998465392098634342055907741117970729788677492743007,272041074794409176534129504,3842681952546502449131768650593,2079960525695456534581293456246,309522645521213707139390327,3723878398533368230394339826562,309522350535468914121022340,3763492480380958365525756189573,4278471909355921905637561998215,766317930942214448688788547723285991445584880656030709,3763488853013491886679827848183,276871169560024183193869304,162184639830051325739460424228714716153,1897358344025180857636861336166710081741166134608981671124930420364004235920448508,1043083780656736364876282893184300597789673648895411212883956636454330550757415030268543474687]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 20731022748198774542242243325930476361472021666361034041616799426939899690043365480314173815462075868972582671318567383888147365267480985247093182753701378542278523817723413876319871195099848886618079312906070009292756913533094313951058103771623971874144326638854550920498941288763322283432256657147551800737134137096027478925348700902341836069670258876822337976415420284056249292997897963807968634698358094469123916005718578099212699703239436188144764800088257767144072848896581204262612131764518590897205913544374175792446746019326608783934668355880536370079108030430620724265034527314273211446409554174613646459339549836286475191940331710180836996302151932484496815058552619627845927505992445802931449169040797771073261366664772612513105969391506413022914859340861560921295203586590324095693773657621688812278850847517779961377373659660905221272729223929024349285056926641553242888597324405595494355745826452388501651264045209316217161586427685754938834346108627250719167310340879837347741407102204065187111872380762821112040799677236828206624981063228144437345211450531865830577149286719100567904347667811747213190071273571280139059078371334018274275135821079316024856736697616001811038029870976502440490712532376109479617603230731465371203200568901420705523527765298567340213463545887986358134167358549942624149078464668626047003732894085135698961315363775295349904465105657392357845411456029265057121841866021226746899888634771800083135247324415381251630008870761591792277448874122306249047201372396267155852163012801917983705343187626327570051266022309019819271578530326682690439439549600779517429069174586451218102800283705868652772674066837195533302942673592765229888833931190644940543904414904265929248715004370539501841241689082602956831253476529666210348588194995351471217415411267712586727434552622286121510288352077915699298522718265562658365397345394240799545368041480977133578581452745537389535824292023205873093376052849265962699659380823516313974396589581562782678701882608333064851488614332391654598299675823371561050484636824971419029131026921526175458722779974245572505931299063992879013494915621161042916654368929642044316112142899757646663392305808879159411189430610479375291559175676768641348426699384564805155002918266670653584834179480538585346351635145382039391479527421324346804716337411065824621188346331947657178801589778253671594454694803146770647775584465590818910354162090599025371239244316965278858011467768748979064899947064883487086026768775508126338453869805040888534169754403552066131686141520347059070609310908365010023063792629105996291962880098962740883751468345656171926735662335815785279094534964083707553845327657837186912149154103305499136268983169583027646863197179209495226806722260030948237355991033234813908495225717497786904738032586691786681671856351214896897626262382417808685854304588639713111688827773320162557861742539242229461383852165459597629576023698921680537387257304479108373214627424749167780217544116842559553817173215649710960124199029670740356802513617715477759578243273917548974819133440984688217427822539234356149907346006246352296636878523389299443838217045248616775465617072574057788406974720246771153656476139154431390881129974547145943222261870759846963594461918043291082918464932101509515525926656097830096199402583532561894391344644256849893958583384178536815681459076595418109662438580977569110665037623333927822300669598664649216717160486168895963582625045829131654464238584392473005132525)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [443690829314598545023638564,304673068777850539761736777,2991152077334816495582800190538,2387020430027470696815352224843,20284846164652564932834603175615566,421299991828203307527619779449838310633128815795617086379891530834,24795162489738342734934,301049538324314381729176665,29856974723799454220641849069542491,3723878398533872686337485446237,3644650234838854613822638234719,309522645737417289002294368,3109815400085126236027799542881,3119687488328099291270843735138,29856974723799454220597860818656357,3525789855851890215112350801000,1901697159595784008221312687209,4169507788863406813614908382314,187009079664241770298326834924142277751243713209336770984890270432526987994968531935566955,19797969284462789789188843414658157,2198841455831238706829390716015,231607591786706621609861845344108547055242517892027033881951075190738016935026,25962128094038823589385652212341875,3723878398533530359980925164660,231605383187425850378071202691271676863172259634864189866231159066389578390646,646734717753042337028198779634012667967443385376659017978070834295,640152699523757512859578902903783265947512441914124698524676398200,659898754211611985365438533094471472007305272301727656884859706489,666480772440896809534058409824700874027236215764261976338254142586,671417286112860427660523317372376657812592061657866005569579949179,651671231425005955154663687181688451752799231270263047209396640892,659898754211611985365438533094475204277712910598430946526139686013,640152699523757512859578902903786998217920080210827988165956377726,646734717753042337028198779634016400237851023673362307619350813823,673062790670181633702678286554930276047167159226796295791648578688,653316735982327161196818656364242069987374328839193337431465270401,651671231425005955154663687181688695250667705952404879496984304770,25560134924643819481850468272796535099098998699662108158488187102893998316018519448708,231605383187425850378071202692733356906467409254044576816439430887058119466117,231605383187425850378071202692733892189693036038300958727003952367692171910278,79549710867310297260090782126833361398231897248432041531710599,231605383187425850378071202691271632288908440584845911578591710341156053326984,231605383187425850378071214670836248620210280888743577135732079681592879160457,302264220284781502168407178,295009779797226828402891916,430406665797251917004545167,28272707666189049302787806984667181310854309426269654485792046534623763600,24015492194255641885658020816919697,1198462580961709028253224443027,2307666527567966671598116445332,308303093241988962637880471,217629080951382431057452184,2525685431496448285460955176090,14848506667860637198618251117599902,30505942512520507732433790361705632,2139382853850607218198875577511,2228553225847157128277437029544,249905248999749882156749770228532812970,31732093114755835894955,2386991416988733892787251748013,2416724952245188803124070227118,4040782583748739252703300099248,309522645683327902709423281,3109834742898240070093789535410,309522645737393088470424756,302264220284781517737893047,5709655073123041011194576762293204539349114041,3451292827882920487938396598249208238693187772129779597608335766363323,27156904261108635737277,309522350427382523064327359,485475271135564144897011799743392318479135270544568191369907150016,309522645611279106643565761,37192960000856573123779,25475914804108372118465889325882564,14006403419806988611851313529730850123810413765,212794558696989164661415110,302264663042668083249224903,231605383187427501106403307865838470926587896237350083612916848559413639158986,31436566948994058132687,29856974723800044570495393638948048,29856945013239101721368796059966675,2337507670653596706383847398616,37635645818847963880665,1881890116753464543982989548763,231605383187425850378071202697483950916980058767448066719078053368466000518364,304682955638128525574446301,3179136414621700494063994936542,25962752060549764262578406019603679,33059303885337755950306,1881890116605854540605524745443,3763492480381408787072150281444,79750578122842671044533527388213143309005655483988670039596263,3451251684643919731022140562777051042603368844519012087549008582974696,696967412583883564673603673563082477542633,24096770406034376672897843399367917,7449145875023738987270514513097341836148743407,231605383200915701962421927852003604039284541901814701365447301906113611865332,304671740017731697280589047,304674101705382887438458105,1604554069186609381551642025210,3451291170123989365577197699250797160013565235470312904740033946623231,307089591692989752648965376,307091952876231187471572225,307091953344616543834381571,297422908529473087269969164,31436548934595548847374,1604554069186609504699092344079,1897355626061918475329242221965403546053935980315909264236055468895333828127005969,1897360154601413892024652516043551258168417875134501821499891336289478500542749971,18094048757777163173572500498160919,15543196610438481195903676133623218967439993950015661710148286684651482584837199928606,6228816243121226863909629223116287410403103902066188360999,270825949499359412725259560,252571494337902819915676777259990654250,307092838319823579690933547,6277838121764090441392714130506352750271733448105080036654,1663987280330503904185997368623,304674101200973132103195952,291384330431837069465754929,421287737822105285860547286850255464592737150305204941723404770610,33945143970446965906739,307091953200501355758263604,421299188530832643557857147680612154825178546516507355952295877943,6277838121764090446854513750127754929840148545860556725561,31436548886215157980482,28272802098412620302651901107970554704899033923472906475044053428943101251,22716853391916786698027702912458052,1279385919543992307586606139369281962061456552526417108845049977613363947719052277337194437963,3451292826476653638557772324617487981032008020977177545272710101638485,696981373615767788967370575634326090685784,20122368936631224314107737525558617,257528356446190115055902042,257528208872217734170647899,297423793973223808626892131,297422760919513692418055525,2416724952245188803117626334566,2525653999425120090561107467624,2228552017807249618943146270057,22828256851948549824439229732664312344080329776077178226845807289238180628785962327402,37783526016212301487468,6277847101230194836635031555817926684664122830492938968429,37635303532075701673328,2535609512109836822241314643314,309522645521220304209157491,31436512846421143690612,170161630516330247943360097616442203510,3451282950636898315877870920245806487894301512640450752804525274733947,35126762546024131370364,31731696813386354171261,51427755753133401717286369451103998348573694513830040767470974,309522645737428272843038079,232140323704159990007340416,33208012896797813874049,28337225650451481664898,34831578539479455079811,1238086334215693924443173985668,272037974534283957713116549,308307963849053923833486726,308310325320560923475385735,499298908349729660140625288,305890112173789270858407305,259946208121448173377920394,421299188334649269084241973010318301098999895938828596778479558027,308303093242002159461670284,259946060457416992473521549,285340291827831633759870350,425564321925098646422986127,3451251682434281774593226334146894898783046351519928335881487552781712,3451254973442881489521921080946914419548816409264118206086333980908945,28272842528456580651322463128882746154162183281691855884542211097024175506,3451215476914352581117234704625144311930815858229241825039353982131603,3169263123504034425896656477588,14848506675115078568832278264946069,3451291170123989365577196851811588585860773956835347792474944690363798,421294366515115605666185674098335945842729667665908245926226861463,85080490189922562566457277885816675736,10385792179652536075982462998846873,9817805478960702433045069677338010,10142413177600879592782470374497691,9817855003816565987181850761928092,10142413177599551355144972179086749,83086567542009599306583115663353879967,83086648701388798739528118722262113696,231605383187425850378071202685425313469250388798495414874716644540813368499617,20203696703488673520364641367891362,8276074915343750101992632363326883,28272977265655720882808402456136302332664549996862423002077430369030806948,231605383187425850378071202691271676863164284185690508851116040135477995806117,231605383187425850378071214670836114766735105149184740493287193616841846627750,85080733578837806386502376248216722855,257528356446190115056688552,28272141502371319626229396322123434821015100735346130489437730886595583402,680645826567266807663659079811692598664619,680645826567266807663659115866879775743404,1897311299071392566297159292431931434721391262024886209424471623955751490071764399,3451189148238686549665204816961096400146504583235283608060694753615281,421294366735803945209810362077888855869390498461204161670648602035,48212261058953483869403431435689171807481059017806770703474150,1897365582245168949672463034492253770200054473037146543715996170257064050090089977,2377066135566849734131819421179,5709655082429259604167840949102889741117595135]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 298598079961482925853796695142009669506844655462864217228359589936291121374983054574390263327230451972536731117712287184772948384488109299737895395876556245429124636965073674111151980914896655384856971961939516015976756186178846114283885766784268820247646142780367219268346973000454855907766549876448631057480675285651969359010305413562319248126950247251918094183122583785370555115047578420091063206435423101421535186120123100103307856164831792609514969419459734262783177084889691816194977671906917394581577127531091717985616830649699921777606879808423593787102125941810426191609675681752586732034991046851965924538119774663848460395587471431809942129203369747297677567920874416900086919672057626377626336007168473375550180660584826936947449284612027669625995271925009987982355077741438297756308544129213831753376799696384568748332083422708721561285940268573539984426698811449083232859496678152075002179482017694636891338149869358557845038840549873784837725963899640220125317260244333524617491063605367009160547461089432462904358167142023533292072839792696246099367335702391231041701503416477281487942888376485300114090175079847253519007316512552961110130427049435622954219431759595878247585393938969662863867737445478045200704475776017385786955077373038704092573243917197594563707895603955210775026743606452462924647215241675080980239312787613994671852598458585898197973426968570798294305710299761181210365268926565942039744874718641394958514857683654756332995642097900429040635291233626190328241470446706864324508159694047812523159308023333801414422061575464667806234185988953470200367639051344102716830794307827049417773664518031467559711491948717561182638479778089287610153645674805679190632270107987766848454775352619718583800995825536441210437784210516924297285980348277106830479021033359650572232298030294498164168223949874393206414628180916531103614744684996291426832576071921002017581642147182527153892785096112234676298631215211126583342202392569941893702524683183737523637306630259656673609228147059582805751409688686887201746973721762159869073432813707986714490614081078200947209398941801539865814242725627262178466654323408751060012256942578909940500209735844890061765230157062091037622567377310448772387419392786523456488319580003780499180498977527649865698405003041173155624251939902247467158762545814248411124942614448894109674181458046132263605028442304819899997888647290570272068935977098133849910503705629270930728775549949666804542400146862022256926317511545555264937573090966100740143663494458762173847624505577236438651853747001326567544022104084063983685648395967221006962391429436919975543639049181736267048736489396021341728589434059259862709445912007203200975869285334718027135177640250297210487441415377100168827970653864558342041518178031973114988749675895381194930208562342377028013999051010196194349902296454765707240927201764921589350959668412948381605487887620653499237673308074042992692993177785449483186800039689958120037947354975331153471831399038261163890710608995087333019919149974500103012383819163262221267858532576395554383007448821273470058587013429327566490536411033591987546379525382453712425555693725542066445558420426342135153061735583242843266291866732841106072484932855331529320237679256346108311085755288973534290842918362840793800522607035735944544823641108732494887516505611565129475378800545102943806054332194754249584506887757287494214089221006724366885847394633361437985459675974080093207999026976636851252639215835921395770678592132357180934122990114072748266600080704356272045550266903780742546243795362562445608762393427801449866953837074376516903323670174634590060516685056954119232274746065029446325230451677063508519077669463154136)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [421299791107980536802304898459409420143834783914750399352134213171,231610794197013179141882278174721340916571571220722147757781053377215783673397,2268149173217337386396398951990,1897355626061918475329242271026214037450613474908761752830017971330207710679834169,3179155757435102593695609003578,29856974733472189105285962174602812,301058835699517911549025853,286550102550648480237821502,2476177510334555939558418128447,29856974723800044444341829394275904,34156845569445014835367112732188226,35421207669743718014535,51428270743460265113323529417622082596847081615329317577203272,19797979183146072394007623774641737,110348280337824833009084591246181799307020939501132,1897311299071392566297159292479829594327656288801540084151781465163722196936498765,302264958190575463235919438,37192960000873484820048,3109852884902137712962876284497,15543196608625033526311788583771842098512179621106772545679044503766888853234477604437,170161630031037198442833901172301799000,3723878398533872721526152502874,295011107998866309462498907,421298986461992850263227857239351426685211918999515371455628353116,308310325320560923475484253,307100955878227854523047519,2535573241235889101223127457377,1941288268015374266322330492514,3525793483662492838916586085988,276871169560024177553088101,295005056854223827994549865,24339961177120203964150449554628202,167502200929530090801243688399400017515,259947093583189105867464300,24339961226686310358480019850042991,1901671768758992858288108641904,28272788620077358583119477156964579261068401254112002986375708319780609690,232139437972214075796954852,28272141502371319626229394859774233046992691991864953828602328024975810324,2268128621035718097731423149846,28272748106109050102370149978983537009825389106714628959899426232838037330,1372167394649112762597458120581828032470881,28272909939837360760998553158532470849406432621261904418951873286026731434,18580588891685641199417717434392493,231610794803615270161861790048925747865026617115454849760556104584290408767419,222469359995307095705198524,28272748106109050102370149978760518661493587428451403648214565969653571555,3316389413697680741716242947143330221187233617775620524347051547434993,189495696209425551859976258650737366984339452826054617165388983352397264130966389351653375]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 208320299558641590489533822858711760159827102187714720301658348760359967526870264733662214517942467427495942262752838684914012757752693830908592046569001718212613657341193695331959250164170803761256517374875085154268830518165479462192207935415097718517120331739522633906795102105060364210015416177517316034782070537554397710471238961980166231557203328189864086141239704827234369094257993827000581688242127574835002570804297254783543432383855571533594655147386340905224309154114559475633295933199554238344741283559317202207966164851424111618759847169914783865430555041003603583306864933855413847255741979116339737618811235562571312079567362582322415273531988922538479249505813157055442579967236931047160241728676384308291122395313457955427530671541039068618285659276368978971738846865300334560273660706021075666724831664996333497063512618439659922935752022885755547754895936839102008552899484912832825465584139529690222250157888088652482363646888511418241675759087106312794364714213080871500149510085570386062505375847295234712908981897708133567039424415332754825640199173004573380747682977282265644428153423814471150235098382650146339022263757875004978653793357909229627121246081334514081433530274096383367736792877580782924257178021430106025675973689033168994986171566828417743784992815509401592519420343738859640909417028777581632310714007801258972044367096771005778391797115653069615011179244230024834263495607350892436232892593057609783233787967234164439555183370148773998127227140888181042146048513700927304019233859698271370451285471685875308233063338369459891091880801008864166664637985651604876200065891590862461271908873849044095709286370503360433231801807228101297043142721727277547857018596212683096255036757827044639745105479727407488263951655305469643759676869667514069623751137059850438086874270167440240043782563962423347636958200585021037158225415106182434550028555419183749889385132076648493030314702747040487880866700092224219736288120808964467717105427135530866936054062038322918375604047113838533514683256376967819420036397234341110433625990670005890894307237219218018767040543500833195089070246366939651216650127121733821208392775564418098761356135897542084793596147368238294813557720740478119599873661967241811159914964290414002782080807825942756789072491084329865069055696378163751235736948570223238280987046290543486388585143909454907155547580930353737259048189529309932748783575980416393189092099215865196488710943490325889806967090728941833080434208283257567380129485121473352195797688875048548811355324867755960379516277432052632756706878794075504110306422647878687844160602743697396201105261475639772085319994160752145612861449250756190703494528849026541764118244737376598738046608192850541035941066485498289959512329048847817446310327668917294506633524807533324090648366459175515253246605505546058447178872703913164517387745449669640979404082192285677707084489330883730153409013586256317944555167973443192189575149485329481419079242686828485961041214732269)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [162184639830051321607119529142525272084,2416680216823981986503558209577,307102579389785554361950263,275659881476132656893435960,48213732542039745730175802227080623088687347240284957961527431,2416681425749801598933709660298,2109692848188682590625582424205,231610794493575883489653958328142816812147969167545990168721265530642655256718,232135009168210984311365775,2139382855178826843498389610641,231612340188193213719252502853448161400746295986111962804920828132583328358563,1822441189131085194763027259557,2525695111463303382172450365608,5709671412662073895343855719628955127978795198,2069125490060475883376072430736828223791295,2525695110135119783458046681284,24340010752750362510993420037791941,1938410545323262848902126572510722506498246,35421207755485221396680,307095495119478711100678346,290170533644862905122595020,257528356446190116398080205,290170533933161450995228992,2416730996874286876269943759187,2416739461273719729719708131668,24340525741858417895026015740535125,29856974723800339592255804840255834,5442013464301227563433993512403014267075600767,1306838495002627783661404677102453683691909,304677643768475430856466839,6277676490278754709709146789049550189473076618720695460251,421287737822105284764197991509066433381623735552904667710632763804,37634672962157171810718,2387028896198043255503705383328,24794603920237097361825,210377887216865713497514402,2297888753102746234881818403235,2297893587181972508024955380133,307093872112330767941444007,291384920277302867188097450,10385831803403281015463050269532590,5709671416650001182430174320750046927195120047,2060145021258005580073203573169,309522350535468910897963443,290168910637725959495098805,19797929608717460338546900405559737,2139403409131369572242070610362,37192959791947214528956,276876482852898320895091133,10013645283507486976780932851906946686992194386834744295495170253459275661397073614943577292546503,2416744297419774144186211934664,2386991415808124235677608485321,1531978380609468582283893431698574342929846193625110301060050904590931734810323632767958720971,187009079664241770298326834924142375845925932492627951800412320899283205468719175298130381,3723878398533872699523302990286,421297581494687717864691937512836575752164498673908967751877566929,2981110748332759654290761327058,13828062789775710001088009932119039520344318421,24339961226686310160317237124538838,232139436386788674066751959,297423793973223811311673817,280497946928776286155481562,276877220794718876200477147,297423793991242609478181340,3723878398533656513543022617053,28272802101696196740289488652273525708002417505535339367793195698842149344,28272990826266009135207090438401645288143003771123251895491242536381882850,2436495720228595432262971630051,696981373615817341632513648578793856573925,231612340713977999736476585384304944548089857597919237841794585200570840556012,425574947808184233476792813,203122855550841327644320238,270822702007711314342683119,308309292104712417071178225,37783526051396674101747,309522645683385077314593269,31731822944967077962231,309522645467177119419146744,379619974628471217819820537,1043089252487465343683726096670662354524546927539714751869087047229339953596341719178621133307,10422071267214872363013650776050569270166776189224544150015]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 163012398980088849526005338568133040608334600997767681935286108010225055195043111074408490334852928489454281532957759482616673075337650122775030417977539278923620003924567008349115780368401710352052427711557739974091539135379026282210385912927464043019220893151939396333028602122118399068499827641529853142524022013660172232828887940508008918623656412639617438350211297989745568251050391952878940255753028378210799059263951095945959196687712501282308622078915344537444955347962971269952434218248717726048561633488848876395278753686631105756846626417940021767954872158098602574109311773596653109307901481969880623698399319637977164501346436904391552599505825778032567702741806275957554493861719676816193580396090839415485516490044452258816766212076739496998812183510892318192720531361497469943959493869164450852353959512592407166078426082575915430710526414965011768461093899214878132670946791675172002339474612407414929169905963526093745905467720582449054790578880433432884462157673935449571503373392935227859383768579407952612284897031627916759117846048985253737724083256950397068145678637790326665694035189686437038279923769276838268738528870997203330309353229194366754160706504299986307075332478073777190971188444016792774013961552911598951206108347535197883131684917132157744725270875126272605458707868922774609663960212138889051474344195821993967240687852392178683837301727087176424240849920390710756240176192516955999647093495744732149469362600306818988917176557613150298998548767969867457871767044980229051664883101027925452516835575369713868429049476924599465324185737583620798385449336434844724658265894231601762869500246113846578341328885432063693072151576380531264547994636082536957711628344865745163271261416485971189529413101235440788915298382606755164922912794793100321062809700578117489936210079833336579983082839683766618240005408984904824095918761619097020788788404150691121688081658890463072816962295672591517214045991006458232662703829217071800570734449551730669270241712528917511508642644789524521930050836974394267145016991279828589688951602597553678325905870623177314064970159311213951370248069956386982739171166129742289283890092156917391794228857549013020876317785024574190742709398442361399988242462421688158487598502015563020617101952665941359012176140312554469177332940788612219148900621585677052727779230898568191575199778807233656703854927681239325141461427830064873209262280125616244864169375992174241482726449653723120396342511382696218892374460908312900770787774628131835045922141577563125159259714039554508150201019330634848212681041546173193225992118889596888513936657443668124428141050789183703391690563308751575616097171097515377383699406108693781352132988689452052427301202385532066616213134795675377265406419599862854715023599892803853270399929522565468621551400210477725000508243634004360342011150469675588074586398393256343354761109843250982187108653580881229705475696030484308323784650195322917687564613121800593614776606854487183065234000632664181884505261160383126226800508936273686153751458792856982509323347363237780287488422841266993600589784168029924117811734499744915886381807223493759910576065084747565605114626758755914560109545845)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [148889114082428728633382829074291270317,304677643768475411528721071,137397033194051636229288818248420897578831257707214,421300393734267062577512579129925505391812146189578968723025732310,421300392532781577976469725111274804013593912852402466139588174603,718440598938396401431593719081824176582070286134059794,19472905956179158684737846124126997,3723878398533872701730916508438,3451292825471924943262218772817650912014025622267589324077120649339811,8544950485253347205674980041336255163123128725442011184505799480694698339548789256384986924622759,231611126141420700544694395463987477451476357461705979231902890259131990975401,1372170053591684048988047665231588857750448,275663424097671534777639858,152214456206952561939174475619861996476,1742357386606601464562919622258822690644927,85080734143383199721626390246577939393,28272990826263799595393240075293326073342010235691221694306535892843930572,1897365580478591489298469160360508480587540031613182339403153453152337004569469908,5493098637557807953066631401168959368207675078101998380015,28272572899366407444961983819252907292902597590467506322067552697482388468,117304004071493179282447016741762973937588328766007558344510872347174190380946518394224358948280378367]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 10672181273000334629228418152367541558632028127760242668164152747406992618433693781749053761016040029579521268225810049576761852230966852292519417580607415815288135801805144004852589082641194426401345151284208160840835484004156150057933998705407921210857968857849317835794109973569734177144677742181746765139965509753583643842917000976812693573446444730467970200525029196618901200818943948418258574206484165081378509037991184747617970522120789395719839731176814622074677312409827224889677325201822907499623971940006158928897205419630547295270070226130432052954154189820190670892012016150225951631096219350663172401306339692367843260111144889388875341987257678160193125968091185901650469456964713093982371210006898296307695083429258994418283258598928208009922336533463303260795155509767212326761573421539905591617592478403229063433172212713936813619699315642851190536245923305251224950713566696031472361022827443990646169897980070867806339185786965984154551166983015788223841690279021401365117924819917730591725800273891314390523588927607848020686827362951572790669379243091056208544437808212689992301035435747339198647280108970024948697471099841144073701509814613957612517259998251273584248323489095160409319496264212977736383533698505766342208035423482776212253784487613227428092941705308618254536360293209408405101803590618404746177230612939200054128335800948280151746964812482658258970259440895883800165949026422843886360666722902218329665830293662705288210490940808523069668177849717405618234164119448824808813302123446683518038062455289585874067193480405156039030458522029668608132640061052887581997632479690980391393700624958514751133524889327262340574382666588207370557595808675956324676605969305129186530081294113170843118863137310588151747145105734408503861455422574380804702834823887562390566097469018912328775816547630388156292919463880371190850205843887610902406995033388616909203378842324807098543603440483680582437236673468219139693330180055003310541163591985936505483950639729101606159605028139785251650234467583500868488854492674784822329401838518116299382206346823219153415543109563602253870956551203073192448799822001841681426830836653291618272279934263063726946079617525523306120633817799971612678282857731697198257531931018764533546341235105730627372407972098010773503509093193116074088077292424932445324094811419562766869170587842275399864579101349852777485316067697408882511044104816800400471868094563529091962809628707335991585387987667722869559586869523410131530132673655838860807818346889456337767890743829286656030507971844009039784514326595511226426678989280268273248193791939206389654451714166381984158015968511717529419882346476446096458480500848994117474213389612625253174069517812602172471067960128955132915323424825650545711817358988157869939370700029054555233803886790642975380310192451099838800)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2047347418577496177410013833326671870895148,7211431653033528224243208429879515311710349009090601169985537445031839310942776594251590830063573161727960144,1715343948375298988143011050451972478834979785850775284324922005849890150395666436987296097383,3451292825471115776636079263696007782163197795344188621212236666807709,214866466385822780799101001174392928897011427685485427862175382995010096980614217323455905,1350402616338675437877422097699664854394291,3763624253738522689202814821812,2816295219610163644101240816651945864426349093742934277323258766347151414803211712,57121253238066271962153473980766905300630305690552520073179031865260484301478863385859546767083529797881998779854,3723878398533656460770491016655,85080734133484510092584937182610105811,2582546660223186244231237744269680031882272443186428542442227559259425385833369931586252777665704011427553911095214646761,1303829857093992086537673689171001678198541455015855127684091597245039610900780864755954361845,3793066179109150065068605517170012526034276029684640519958262667392695979024529470089761597297241343609354250093786867199]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 2822946108508893976155534244176919366534967497867461044649580091276769024403864556797439640897867992922032154614488817822262159105224411067948172420339044264803629722862253797060522889136140348861805334142247407108280462539232287644895022543997264320395870182126226953685605382248495262734315318131754124667288045389302172958520843901750079958689852443467623542792092910367173949374253761610035998418694684352585084714013880775724197929949326418625336885834075192854849470966401482801232004905378363633462476562051378327662049930133433640465700213990963038993855261574328390615351323118951534732018546389465621087783125986252064430461006809266055368909924078424419708561864280025448564408986220394191950313923786811956072224374663813054501477180396148883523784818538651286499425439278709065788642005849223683211350970477096113163581786271636061350440984655779230190012684294901828562189175291016911892876262466012596803948744620353183563934425827606706704365431024222348630700041647831917524958610359438657614391416623317291080446168175240474047039651970437079378474159990430914895450868909495957504344247134210830105827038892025136369824928752469183212888617343576601250731347842451471575396619779931488385325218204488390087969905831587033061045688637893548378018156573233726016770501927540169073886858133973665683557020901284649108420519810210986065746138972940085742873954745438577922860978784478245644685909006447428527561457833701842437476241698267361684982995547466908166948499470425406366382980746694446476530607860631221063718788551267235776923923042685491047817605236287229123069407372382294284546211737636965828923049048819405437362953437625837283584432511632727812203841038379031147637543258366571045067026124236278097389814307076109550204453123477407247746632358792396383478255723767014767016340038587376654218868849319145787675535762380966278624091876791158605816949510224212955021958523133067417922078949081837038006724559829704348559459036581197676195882691082284618928319297474235013134062030626754858430958292915351632805801370544996946600392055960130205752796291196984301412433416730143781686685628133312029686720590364807503601549423644625096402421185309642999160141803866608229550257531216955880276458353008054550010971397415393389356848524207707136604882987974306390134559382368470191974701680741922099926829223466217755745756542331825046627902159861502062753839951727113770361034712723467285047490976849007828678491838680034344629464125479230851086991057968114814113670134505058142007846350602490984994190202867699840196343530835749804459867645671558707665471581308911004899904258339963345308535627528561716100012649156772148725372876646868679302652276895813203140791575674952491245167147971088764277511378741447138286396862378003949678251664109225428)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [308310325320554328553400062,421300393734267062577646394494141574961152483123316410888349984683,37783526051396674103214,28272909954654937055606951671910554984188644369765290992104601690385590194,3451287887552182277727750338633468761985708163361305059139880735909821,28272990844359930572736027791902356760276385892165781422879906452722853877,19797969280834093634738913020618742,1017791214227927064858658581561290757905919002899261435,1328619227943672996296959695683447618807807]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 289388549646739549573117175409826238619185126663956925154974473767745863426385926374563736186859261148132709520434798787350226374950590677418567932859105278129878059869993671337757320734337766442593838609717567549063918730280230867043450542503969114934635187483942732560213540472297664146727527852267389318914249457983482883535317738960615047997066826214690023796905652571518281506349639228013584350364138254753899694784105473436128780058420854949070819756452619495303444905835931256442336306292479975935629412679301343422169158602928743438637691634303138170112843755218872716516023341529860872001050188902826196872372885701983442579279783239295143529265754720458122296664628988540225591275285744635014112315137219551273678470898765156829116235334734209603618889147702469845982425531835900440617250219562430840483798508539991869245803184861657161786558431539021776314519914900604220427908808265027188726208697245241009584084037546045950225126220835512931297526998294414680745170859250437260246957811417201155695093842445017302196106697969236625602133845879031018392009487654867565880252428758656723168310195852446747779801709206723159714059293157405084090038891999792786739185205395650319731821031990827121330658069043834793912697139487542868991703960048072607579691027728341184258207281340285363384315374870821356768795361591337670623834886160782985010290368781702940085546384063895073550374675805351483831131609293061075953763705722757437486341852008409492558199882724038140801388869489084934855341111734831302727810024064343471300926441636862895682672720802899920648781056430412576543004232782707740050040535922444960702704993071260624929684508839746623872254653938327736885953060401888686985231948482744752544325764800876636679632496865910947479595292095732299419031899524126789843485361452656633220461467227655795694310854592516715331684328312181369356167993566609680557628963339436594254856857616210706482612456618214653809318138396455781490693391216442883095937486942738284303986674444776249382489496311674126378573660375670878707548204615113726043724009003976332080194213263902359137674834577355735524985086508013964827523688527737912321313662662103236281046162594673831750594889790414887647611110579008372086232576473204295409188441214599674104185266789574803968011392697721915229060962307015040095431436901602690814320049020001419068602059315925831423488032517539926967707656352386574513628137465017232291760922721978307049474555634356988850526323684264565567306831491002520712686052588652514876063038553690774370367711506198369470026569613737121682164090801041502530316678517014861151555444015254527873249773359752209788590321237734824000319382356105059540276068020423904695139971766464503784191028802655387281020074485363691711505368105788)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [162184964348592895055781212849294813184,1043071844109868132915945561127858150219922811618390124487292493233395593373802124363494238389,3525789855851890149130914539708,29856974723799454148540266781780228,197400175209253154515704488907918059786,421300392532781577976469725111274803746196446515121097503027931410,421300392532781577976469725111274803746192810735633115851691141459,3451292819846832621729613299299140459050258324931084824668250748398008,87700090019151579462594316494562026556329087510972,1241477693559626363367014205346712095336894,85080734143412216007620714575462934975,10142403264402074464414031326226880,28272788578939744650080337135619511143687172322961942553306619186678376902,87699554801266814727638919637323482995652943981003,3451292822056372432585724928169338336019356903399113941119590896937435,573444380625238497717973829582951834198115483781122673051123561593539228763870538187086350322517217651173,38482925690790485859458102872603503549758272004432415588783012823778753382569727012010610838737567742223025220095]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 41593910448850038576040045239431658449869800679664146546991549721347493067357074600825935007352540579225930073234011434354230894129969255079990027310671133414629545879443490615814926746355707575797398042860335528479292483188295030490169855582962232479822478132332990555515913800739247310375413192428939437615953728951024162125902586280481357314407024868949475007710717778756170885135472418399054768534587274996677951395666580818278147614150823259413448076470864130146786148154876390506968368429895076254091612564956863756265223848970596339402416723355141085517910303246595435965542904673089339498122838374758113463592757535638732209493994235471809997013641007669875065130850105020119402517352781731346125212509555501625633739591745722802557629543391781447254341098193137824509405899684526995691642337824293707514630867114578361238755879038219787354066801403053595275824347216375232859107898411137904936297358712893080597062620437214054066849237417429171404053868111744084472657396822118864794325561171543414555649354423290541575523801503362785545492582072506025947944373117822462073255964352830235068257575934511124403211727305441470930797618486461896732915713766630379017561068370747605754610715899666258594067864723924905769541260720900206751761084310140633628013956713071657771614400208672139584986886190981655316225003423338549042154665207942744546580502351076741540067052923070188967428464280034965262914173538844625909455605990579990758260725291057920103928828700103700797400783483084189563788901461899950450712902544955721942592383588053894092087450701459832415603746443210363412251283188855436087678534400617470064259512671406794756295298451035092534834757635187380096878020303328742537360973052694025690761623304456001256737448848363924379270782291596301466634021440832356674851945140298767763707815254965690300878096246224174622500202093549409341979979820178728190447430341994970118228407756516251754093043735750055912284271039630009315171783241971465880924678046658881522255119225774968961530824221537481426536402602981693678211177628903755427222342204588108268149389351668114134941430080920110237293619889582757111120068108854925086722008329037495617667091187983340024407119227159146313817251558586104424178707340643029473730665329800488491387001609998100738084107350418039645708194398178726196389088545047885498533434846632599148327423823176111359353668522527480307541152966174405009485457741806857051815487860502031688814148458614072398176736802244886310005767862298275386927627928714925835872262528916954452342467663321661151900389399709470161364924198099126991343356473392552596980483772878495266077038383208958633187779767284827859948120321035780250193356725398527941320336050650436811015345724562082341185969469100833276154303424331005698350976790224410768870101320738926066466971689046601633333593271666342239283350434644960809749486269964)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [421300392532781577976469725111274966312484823322898026514370439700,1742394604990721202857968245374876093262475,51428270572849313717830776991122412566673927091752089337375393,256320610803686895212604067,33945342142024709745317,28336793078367457159847,2476177509301538271429878000297,2139352630262322930508833761963,304677643876561802585483948,421298585929084018887647318584518457788607524741262461297908689581,12489680591534613516787882594708682994537507508,598938176717083698697919056325898242927286,2258274672583627942038856706743,1792736672964331551774093552315,1822468994867730253194719406784,2535592584787088871020418607809,279289906697023172663290563,297422908529501675373439684,3109856503562993133414639053510,253901431413351854534929096,21614088737310307306545310872802231328407242153238410010960125894764735676504256752342,37635411631660360903383,213351479115628419907358341865291983579,83086648750900355681845256570205645533,23204007592447390921342438517287647,309518217960358054099692257,2535607091896960308352077572834,2047347425798103360846760532830050444978915,257527913670269359289576164,15542774161992847903106329727659918648289515355368637030410362910756553527908207110902,85080734143412216007620734373381942011,3723869934872201469844639755004,85080734143383199721572292067951684349,680636520592132038016979820284234238831359,10571250205477618152391873309860064771913853700,276871021986040802896423687,25962682755250377431154673724074884,46773449806549502104435078530350984275945426693000,231610794493575883489653958328143084437423905147228734843582518467705601174451,28272802080304637470575917402271155683680810286538568891485578796201323450,11330118039870736900258375333520554983353330621,257528208872237526721670085,680645161304301143414795733102660227836880,680645160006038714742878394504207683464148,766317930942230799524879766355637582348502009160903637,308312390509119293929663446,212686865038518680231740483573186866135,25962722369331634563323470496050137,766317930942230799524879766355640386271631006565313534,304684285785520988619189247]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 238165468524560067638242783846202924478781671662098752842152599960787217318605115534018948109516178686477884263075613560384554050814630114720317620430837861612750197743766640810607231552601942566228562918350234230545833482214366776322338268188290412140046869947938524798842904185921687647881698827327127342465859551058607656054100213118156064310068216444049093468702962386535251818684675217919941261149807356098804252128875849254524571481248232052471773718117609200987961133872597913813485937387651978945774768564875132301016034899856488426380091516325568531960886183553056585606247041483412823911048644164560636666236744336465576050401452485982015341355463744316344598445624722357809884426437169705817956394663129746416791064582435672735088563689449753406360131904607085634853491692297885071322657745653388565123802692072390558188609718108481142487248771962066780716890617292106232522867032105944603085370639406609114063870516176394583162040887955128042153648297606267625319585770484342266633787433738283576698064714469334254153480101633185356599278345913675587785526154002430083373788983492939362533211473366430879201338693591276462689003861148310364796101953686991607100573281487806818563335138596142070812081591377658844975435611188165390698015116900889543481064617876383172940521390665900869762002352978549183408502561831268985557116532608563808411966054700685864410668449734747723616519692215213239583137385015634578612871774569293530677776300572866690241022469374600582523147870325349264929601726807817898226063869619117098585982612798554870815683003407912049732181524446592944276269237916970978287333809508089418514990874777848544725972382571362908133922057554689450044053697096363989875185688201129012004012491324550080890651779689439313993101331844357346967657130109692771566621190771604144375433206814477106568758537708425564635168786500158167405850756634633789754045611218355947501104109630902607718696646320514478277264281811339054871060421675893126249666173796897768224376262217493204677908212603119171091639839279385358358201864249393295245095320812168506194526891756962106489976145619502693907548883429632109484741511367884788856800249812531948574899799039400679364553622479826881429409740116368326083619891432155824499283411651042927813317042793454226605938462433306851739874388637651372031636614102340848231137535833171183605956798396153722607995752660624951890243400551224505136326338204500506164847646106932714973048905715625445999449224543782751777264194019310305179967916861197962651835192479754772844480210505880650588270095679050261927889849010205003647377570139148279229197829101855005205930683726146910222317078629113894162911697657596896777096295516822525392867447755297312956678351574945856854645388352073655139069739451809242060472574749050014329784226168029210224755625098905108625950107666874140322501087965763532682899210556056971329842666025267031754265755685962436065846952750573715406582579602896549036009216585406071416077501371252363748214577634425187351235820973634669291289)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [290170534095339431124184064,34535655966782994689025,27451890063096927398914,34535655960183509003267,232139881090491989481663492,290170534095339424681733125,304677644146914154834734086,167502525477800362327216208232658152456,646734717753042338125484815165895460716362309615933450757727202318,640152699523757513956864938435666058696431366153399131304332766223,659898754211611986462724568626354264756224196541002089664516074512,666480772440896810631344445356583666776155140003536409117910510609,673062790670181634799964322086813068796086083466070728571304946706,170161873905238239389367436272563825684,35273525729731376753686,79750578122842671178479576647476179533238922494943344822725659,34978377824552023927837,1306838495002627783660961901197088123169822,1043084776031902735067746587077179585342178799492432973248693883098319938437998741230812834848,25962722349988821413458407658073122,696969406425897053925368457537443566365737,10385772314576088714161643545078827,46773449806566117454382389978762281857601324231724,24339485793635942417332294083849262,3109777922941762106782305299523,51428246052920659863609043256109605056182811789233135535172745,231605383187430792115051942912106076987382390955462845221308077043107763596428,28272141502371922865606926625012894393190019425493773445129373086377979021,231605383187430792115051942912105809296754957317561755841647679909467397434510,671417286112860428757809352904255718707083844749203838817659169935,645089213195721132083329845983338110627360070899066561004081425552,653316735982327162294104691896124863152273750227234460320824470673,640152699523757513956864938435666059112411863302165821414035598482,666480772440896810631344445356583667192135637152303099227613342867,671417286112860428757809352904255718746702762299910276489835621524,651671231425005956251949722713567512686909931912307318129652313237,659898754211611986462724568626354265211823611240475217446395358358,640152699523757513956864938435666059152030780852872259086212050071,646734717753042338125484815165895461171961724315406578539606486168,651671231425005956251949722713567512716633793105207541903622843545,1597223220111548685665786922736410425171387901238992857665848690302512611647365055487947975835,28272141502371922865606926625012916173920282875678925273638645996124777628,28272141502371922865606926625012916181896786922838307866647098034746731677,79549710867310297394036831385933554088711259584624080402689182,3451189148238760115430533035301685034173904600874736628600700356832415,28272141502371922865606926625012894392526297972467329912536037365637065889,28272141502371922865606926625191403815906364513736176173406057818727296162,645089213195721132083329845983338110657070630071010226731992001699,231605383187430792115051942912104917168935060514240568507046129751605941251238,231605383187430792115051942912105630869012639133644994481384679427765907303591,231605383187430792115051942913567980043565402552434977526451110925534579207336,671417286112860428757809352904255718736812541645382521108328524969,187009079664241770629961186596796317318070515537704685696073244699725358502445717057350827,22828256794951388016352683910741737953866029690607438392217972525486674691722258590893,231605383187430792115051942912106121594317305644094859473656248779154025524398,2638438566566199627322756374380858860508985017620110481351156512828407728585649327,1897311299071433049006505516347948892115321902349493587395717178142771552442952881,2525685431496448285460685860019,34156746505225290970786595963874484,25962752079892577412450065121815733,3451287879114874723165113523105993595367872342881233863005584301141181,25680894312502955257023,28337333772007582903489,287758586387105632583101636,267797478502796073839873515756853367112688651917990249012063866087877152812231,554586462543054799764806540942683832437329101140452978410205097160,307104351142046298204482762,51428246052920659863609043256109337655080695019882847637613771,3109777922941762106782305397964,231605383187430792115051942912105809329433365414072789581542690077052068834509,83086567492464192736482694372107758808,24339961217017412576773608484187410,2535609513881012512298602769685,651671231425005956251949722713567512756257545768896627733792468247,3109834742898240070094595468569,256320168063874101302406428,85080409288071159965011634803468315936,162184639830034396645680959728705973538,187009079664241770629961186596796317318070515537704685696073244685218101039065583783816483,83085188219282875150287780710198848845,28272411106775710719372716641027329412420419705709785960563554303964786027,245252951054120384636087392799660191085,22828256794951388016352683910741737952404305067599295903197893153375567783466564201842,1897361961975533218763574393674983270735772684524119770056135491630706051895438732,276877220668611490638081422,680645826161727554313344698854611398045071,6277676490278620774568195208044675325072907770883758009749,24340129601038763005572956227251606,295012731564574978445979031,421300191665526045602685162574656323009698362267198648469345971608,37340443892466804993434,231605383187427501106403307865838470926587896237439215295745395939206376107419,3367340786148932443003937238428,307104497797187597275639197,25962752021863400093065534578929054,3451291179966558455428940893263175158674279674015416692735343760682404,77103905656923706592079835640368344487,307095052487692935423995304,28272141502371922865606926625012916164614388821057896628168686240671083946,1897355631142237412781270183822777957253296671156569571432777155716043902882852268,37488323863312148049325,603951599262690981029455616419404348042410591808933502092542651822,2129510768263911259776335064495,2139382857244862179753859853744,291380788044465580995554737,1897349296553367015794564202038547692276801038705238527400243224920137437432688053,2535573241531181136991503691191,51427657640486404531012866335281287448326210144979620445203896,51427657640486404531012866335281148799041810182388831743290809,51427657640486404531012866335768164314016993065576346406006202,51427657640486404531012866335281247834244953012810823673228731,51427657640486404531012866335281327062407467277148417217179068,51427657640486404531012866337147368167065306654404759493455293,34683500108955326229951,34683752310534458977728,34093276356190658506177,30256281531265033842114,34093528557769791253955,32322316867520503623108,51427927410595833819635302452154966280295892808244771708906949,33797732176031713471942,31879811257309774589383,37634672962161467305416,31436548934596890373577,302267762221753456221334986,276876482852898336198143435,280504588657459513487666636,309522350535453520957976013,276871169560024179972156878,3644641772358171363414600101327,18580588875969162480241204692397520,18337199978859968013561975852248529,24096701071719736882810317157215698,19148862833158561516751495092776403,164842852383184686497463024529152028116,1687995946017542724742188712394883097898453,3201759850767594289766870198895593653043373275083476940668153724264296731554655704,231612340983597217083476023306845752101770319833002777522178827556880695864801,308311653486127635640921572,421299188334685194986829225581194300051944320779018484661773315558,291380788206617160766238183,231610794722735430160409855701705742623146064571787145228348067249563985423854,5709671416649757436984572113890676923577052655,3451189148238760115431265168771999973779510159280491061559824055971315,231605383187430792115468889466700588734622833376970121038100735267505903676917,3451231936579946248169704071334898122459508799683493641738441169743351,2387036148129485328607315799544,51428221532992005875468487504459413062820122097195351969017337,421287737822114271903944262511910349430890181822222081543439298043,14848516562919357773523191508971004,574745025421241751154437645659349706446565898471255551]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1869944310452442417700611897282119656267039061170635959385094387537887770240212714240996769388058740279115473516218504404091154517463492448933175962808345117893307996184173459530260653666119649629865848280454575378093377853943785870423465278737344822491691310390524287478869131857989835738932002652653196940052006575572466509710931559152508072970981810285100074065742358761100366409249263136648020356207655340096034650271232628033148595013528937804982200770652365347817006932585200959552582861850880165118960138555792776503919144597011504080515145077145560040907415147492569430498001007079142663681300523319527672066381879811684083810169722666588696410674325172064363131323557686741457547281283603582232887661444030925650662171922218216726715560677953036649117163499801556343541516111944626756013182768362137352019857874371796141041145353559073636567710641391600062935905412846917181551451982485831377135726181278968145770550078982713631223592067890338681657899759659989984557448804340844818631870088723522270038892181874404728501133143458323969893102549543559914541454629270563748035271344874589093668758359691914581375984936153055072564134233348814324797008368136046570023267909196133005346824263821657246914744702045459208881631046855022980650814307866032923881198472532872412658655501490474360130808256433604994484036182771140368551182024822425617866990386989886367165247579041627439764695583117162678940443781572096601687995951664313320822639575026241864435267924235242626641670648884020742502657420935263592001619594126219328807864441077471757818763244675329722643013807235893237627047569829634896137994503447314213280606145541529346079941760205637497283576065679385726135857353921861053406463134897969341172390729346711130162103222795663998292813469448229933249685484820120149213258587038386885717146568412468656168221682152297058511865165175546699446300263393117875601507204102446730219353211818807355980110535469376290128046237427219599970156549527678987204859407881440137564818809643265164892796796872594538960145975918301751649636396407050651914157871086626944824556764439072799421235427399228792753476155570972093584826792596581257717327881225660506165766386327336020984607072957542478775325573849717161394739473067367353026696282079059258993666178022821430904460446555698545761262018903182727592797375103544208008095270408928140139275542394967215116435643587028772407894628941371384466153646556580766265697072117071147574224142175830401781852648008516458145534449791334381004129799976771493492845117698390288923551714881156764250725270014120859553730567914547169825520183273006162744704629669444602232194759352542223447066611384002278553240853309970075551887154108179144710091544980226465920906920051783561043282585136213143274884147176639063447660332499015977981830559077156153742725763557846044510352580146980866019926074262682962977774826236904832107790869223811698407585661287482496738528384296156363386505870929274180514133967081497086057739925249504644835969145509879450898066122069476694073682229563280628049577192859331276334714626663847372626353563510235997632784127594208831410702858127221975444906984193789422292039115464263184089721761041744813876125797641524117632383809878713860914618189710529766475356890216024135947960552384781999226376703582550615282149381032640163528112968015628641279147201230149837208057609097118969783774644332712310031818416903866216746838066185963173592299667902342140968407214805936508675810458669577166755426995274)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [696978713618045688164835447572113396641289,25962128096456822802569694965968394,83086567294393786155655924213047799347,2525666087502454565110855282301,83085918029499457296966316189734481566,83085918029501875296233543432043671200,2773053392567967126222205529761,30505942512520507894598563736071849,73112570400034631041100810131044085418,5174360963117194438887455758878790776087785136,421297581396596030627862035813885687699172117416068836210096123658,28272802062204087340042653496685014513281935639435619265038678827302563595,34387865826016434925334,2786652440789964357464927235197966058821536827466322671140247376870271263863779096,3109815399789960290060316159825,51426725808363558581953664051128821985223530122781309279842228,20690266502014485256766134229217206,370025041974765648634318965294245045564439932327589766818496186593111173541815,31731660751601301827514,28272963881129687278727730479994340075587336262628304211829903274301370300,421297179662093953384745753858462966128941051391051874052083199934,309522645683327904588476351,1897368296122705293328520282652123788261070564203447227176435037477810638954082279,421291956108049218277523026352486767876141576511235321970751352808,3451189148238760115439303963207562171199613183577396823505648406147049,51426725808363558582057113214635371122812094573329282854465515,2416750341606096287780224249837,19311171596153290128352622249684976,280504588423245939216592882,276869693604296885603348467,51427657640486404531012868331232750759682936055202716929404918,231611457142139575199562448685705708010045493146170790312150520598055930474495]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 866352515415765159707119388967810918559940620086829661970550098423093404097629752673763793463694308454505688929344807382118584882590940849188038594523747912189931006058156805297611650361807954840636111281713228697150998267162807560522637186162254202086632672589062099557699020454570939106233993176283873871860156469621701756270404232005614665827621800724557622755373285669421468797699738501495341879816892264970178636536913306833200102313583593484147289219671441785187234418840493832531470084266980684025556288126412428024773271904132987369664455084635238272278594338162867391745891640121029383855796741594447958940349926804933411891142418141741717377985151216904284815415555271746755145270354347419756783247700003661201891286338515611527024599827540772163967201953721750937246773002384201020970148324485583663307995492591876392829496995972539390488634101426203064564864996712009575842167727082459198685926014901487664144838883786727023428093638676183401235993098908786707742780953535988865993753248215007275160734245038912826298887220389900325804583179420689059427807589279194187755309766775074729582896572311862033882356448663678990937283346182571731625894986492267210353521885196403259851514575307010562838593642362693828534262886480937248615272438668165386822993201657102525489426932887542872243012379449681408818687366633251236431536059090392829126778914185524462611840394131423619679787968727313649503499000895998434511133012976880341030099553139740776480635666388117886561034456998346395108265797855339711194328143924223671740713999759590051581145528371168793218797175812037008999667567771578763782312790666295735284524785739793028822049376582493760874939345044654739887905887473169952794208193954289621002153669482664138449943866064245874394851892991933512862462124451809823550413297104168599649514363194389573456391020263271552269049937666080791341727809266086830302381389768232979764635243975341556876445967441051415308398386446074415387999961366774504534559194470704691258935747067713037312980125219843824198957943019269565043228634918293013978251436360346725530792567212108513053943915939109986506896195882239735486429566009659974851485177069447409455919764481247119565541816446069190058015644567527216330285912024033141596819885343910352476237489690738238896929531357331515579795151950463467820313452261291499031498928623530029159435953581311939682696549637027610509002563114775790644340343638545679383138888879241186125748226658940098528177175495072402983397600156860034472697004840882585130384139348027923584268130068422169774986181702765776789914272071983336958404316933910186880024926380622817396299829015118617672292687742075944081707206322182444451595110823136403740525696667553237383388213025759268569898020167618994253508175640596483645436468172122423799569686853295598373267869341112353617052959764791721066817735351288475923999497770666993986203160169265072170605196778576418585504452952851153908052564840594978368541766039296912046064)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [24795018251400669212674,37192960009647294951428,309520579377813059704041478,309520579377813059704205320,430394269459054414750068745,421295169984137736258074213727828555186886494128172341367120769061,3723869935610197326985517903953,421287737822114271904211909571235616601508026904526366948430622806,6277841117842580806901272556677741890097250054719562756184,2297839182273552999923379875957,4129915476241084129444900548741,3451269778564744189898649818543015367427351130951013547033599755595916,1812561847628342134795824017550,109625200910156179237421476558472503722410695110799,2990990087325772395229620809873,423142632894703492829917330,6277862067006916487256961340680947247789455435773499945162,28272141502371922865606926625012948854987078935566049885927853601093759332,110348994016129655678080628776676897047343280894312,231605383187430792115051942912105095509561769128430814087191682749557645652330,421299991999890700417128437278419609155760550047658526189374845302,51428074413420082884056892499734343186378265667016241924452758,2535592586705766442863904207255,2386991415660280067108142199192,2387028900330870629520073470362,187009079664241770629961186596796317318070515537704679713573500018194792847698161407668635,51428246217545300552610752213947555948256363351956448098038172,51427755732175102862551890874285278213915194434547592004546973,3451282950234845111591137411988453954859865069130495271582354839613854,3451248387005499014220101803845612218712155868050038668115313866224033,421292157171473160444461150846037107166056345988573411032601899426,353934872534008014675695895894258894156196,1871984178144694239176434659750,3451251684643919731022140562777053038554960901639823677320694576099751,189005658092513875407061606979702660976127203377349573982199163921707293863768065723117992,290413120931959393258539723766362813345491806346467091777474423830895620567469,3451289533659439436262774825372761973116160126449471398470373642514862,28272990745629054458128301981896301842157334150105954132078306085990838737,28272990745629054458128301981896301842157334110480992542569605626646508007,231612340188193214120987049835694504690954875280791298083178319004740189172200,3451292815628546686783239988013558547545591765779172338601254164640233,8544987157866007143302850576423075271408785920802799368980778787374426082859806336054049509224959]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 107123670548273989117948398750797609010058531498144429987158631161604636625975603893830558020999677861021737066382863703780858645807067715208821038942602861368876569726781636611858265563200067183682686432069807541998581438141813009829769697989369127367513769720547635452615044997670994172216482481099378035640650025174977517385570929055280397950508592866629125979071676235034682556308384385359939172749337821154553265483669988248481645178276536673338703160212258518431265976649956179117451234077025625822018609649152329507404967571266621557252816611938127774826041322686986330249352572747137812836398684498146583316526636540780970390519733967993117856395643206614824816384304968435244663314936390048704042419444224100858030197936509102710197862752384503964975088145712617549871971669523287298444540118226777165855226320598526133328176127489255696898784371656145478854616842594802449001539629218275794267302073752253307395302800117564140728866319313689101932977809154283152617321831854611849520705719441371538271456535236257507548782687789305550379227811680095125904497872702554082186660803971932278824023517372370544803373022459432781976400762652540899044687801660946966331823388045728118096741969863157602953402363346513735234694503635954954707829502839320331609789335287812368589315564198545462845675822648462628439623015819735705046764256532985162984139457044657348083769203559110191202462963850878551603910996163434842494411370814856679377921788033759179515477735323189946177992246944545615241876586413680518705704479755364855517797340211845284832262188313758171275001776585056288651082671951380271859302113723617090762752132079638513413844972819884064161226727381127932088326700135209112412046374941260239499263128148126587473253209433156437295166922792599115023631521442992105183389877921622167184520042208881970318799316947037649654861418499408372760622693787103582860576712824972448305135052817346639918207706294705336980182376196639075680237833647077769893265581832804006350011818293543952422779593024687376805807427167482235043591731924403118273516011544967130872914727467024389668659076536557082110793763336439914995718648643402638028451109924175537610043188733864720916371390954949507341139342755212280711571639520631858568476966360457000091883919922264314670763712113018649954757795527917137205891860193615346194624196598112512595504371521842664594345033290357487330767347764079801548043172804402587463930072571348699545034896869283114580446090654683483229773270008121555510913846944487986646152848045520194347367736675355150198360526703191369761647531437022606902223493395241059792800884355479485117381181360043670878089593131942039822492192439877809437964562464402475343913519764975274288749018293801201633290645680083874189629640831977786443593564933548301491956304426980436411894330301141568840408739128826943600677233036253642422325975640028795212095082162271013609674746421401149626053978709139172115112)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [51428221658716223126782514972882242166893220722159871101153803,3451289536271081611001199457300843325004230739250549120000452822741516,51426725808363558581937330498003335342289411406335213591867917,421299991901787040558885520830073550245841538715065179570840187406,421296175031580140459550723685797460667663924157337146740610347535,309522645683363088961090064,25962128094038380723412692691300881,1897362868810382410797856727009333539594400362426424180389746617160903920172053015,2535592584787124941598073860633,2327189430696293694024197566677504302608495073515981636176676194816490569805738524,3451258267465642554905456814843485259526035262057512852023525747634717,3451289533056690559076484785159185848183015623904472386406372095734303,3109815400085126236027799712288,305886126668135461525664289,231611125993140993674645764574822548885239665963272005081488377217139244184100,3644650234838872595242509939238,3644650234838872560057064108584,421299188261089490795652106779146091110650772781424667721767236138,1548334351093873667334648684377724198716434049701649189810354808147647186330716614193455313452,28272802026002384403649739313548983379032369444289261602417221593963344431,3451189148238760115438208059992460497512385977208366232773477979828788,231611126141359809443224866506906587368888790876722493274591781704557078688310,1897311299071433050657233897501955117198922528215746349638510887490573590062346810,3451269786801307067612421630445767817839003722556126335867674386936379,19489294636438416135227149412115888881092028948359289497903711416547612087437075362375,231605383187430792316556881230564883974556351549635487412959557295847616459337,1272149491666300455630629935343632341795548090330329678,231611346633296791373964426888580060116671844991107735725361200280306860864079,272037975092747905303884370,15879459185294083261562702769874759899877093973,18580588895314337353836856132776534,276875449727126210991501963,696981374102783342633197795423546388787852,421295169984137736258074213722509127937293007569503254911366116202,51428270737476877543927954493921446617653655151278135354766187,15543137328507515833367586871861497621755516621710666910271862334667610507767455331188,231611126141432219679295478242109406931368996034561368040061578269127819572088,51426725808363558582057121854617115937744999124733835808781177,11330150730902604346321835381511531750827144062,284080741051793663821313185523700193384766103978856022577417289963767936234440,19064335816264037941446231287845513426398974126515483849704673154391264562804937896959]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 2693295302160407601643534776371709174114921347062308630943743034644537431226066156729459858701172866118885057521085905490106753250246091818297795939014381068444344427926627147206365899960107732707405606627430063577919560580781120288464324885043753288486626862804086728432426787757921359367931244662728671817147389552965773927986612686402989296077875911849559233598038100182874554339418796297280538971577106368638091417984382783860538492108680976838625187556140457030575210743588847306563056554799550441640817959072778298537542627691528500386949169381909465489941908723300952702732849128878118471624661596514537839673521200841090703373836260150083955827381568030669569653880825998202952945874113657463143179396794329957516502406947375030971928997276238543835559336488500230247369096539614056069326926381525953481948486969573259395320145430333223242623526087948676568033959239400033105930399177071090399941271163248335773213035526220521632909187336655541733815983879898900217446133050807600558099763029933175261375206392665348567426968992434234462150847352062635391323997667353302551198864147802581148871783256996343002013918099451148979691394980202869662398243971672252721452688322075513695402275459274469080901162476463295212711673619972975762520268001605248597147670122778604832085031221220547179480468081278567236105161129226107621702528971323878761858792671855685194466180532529487354129818780230945891454566233382923132630644673209010788432734623331198194731053674572745969878978357871959494925378517906746313727656888417373704087072898586851857213766775153488146906777518964601922143770813844612128984414311122589923169649699094751619891329376669452438160198469273300118788946903560168891638215975795637804986883657434645541760489716591474245596690987115476006853461668780171776646231859425458852844576054923142294569146607636091129088446146733556821257054596808065868272487445938688311421889882554953266146637316205108334709344247367441376636333711687395139061562072036477203456748733388250046754220767039698123203696799087463031088778397145163217183895485753988416647526530114348965203818712793967128709443612076276086571417223818316825218135214633615689342099746393471802034151513130830141078250255329805286425442952898171138023759087793656617153795739348653713401592109497445657026879743117275814850016202983651204571762476751172132679625613846044878713929456509856336516014640181359993048327126528715101501530158953484266468912768675762118739101567058552270857452287439772416763690803066244883689552194937778963672603568663834313393252723738166865619569321099391299090565553032800003676771084049729081851791653370248881790135389409867062314217876288823397374714011808065420919937937719899460532985003749610969846032348647305945643481036088868562476441172388269252693111888866968922273783575939854063193005272375518330747445412040164000318234657423781770330405701917827203837713414394688396147047213026507769697568364)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [1385311790313385586789313951032188993793935308974860813911084838405797222996324218238025217109,2416716484893934514337261466710,15543048360374701918019014651433595322119247984233381146307112831552625476195212244065,3451189148238760115431265168782889674459575922425571827325628535190638,421299188334685194986829225583190251723235657145685964698739455088,421300392532781577976469692439515281350853112696507477690961638513,4817527259872215459177427962882503084426278006,421299188261089483122634689985165023193519705629109797732885116023,28272141502371922865606926625012943407145570184760271448830364092198204536,304684727138066730312479867,51427510547856898714468326505403288662178830654743874201105533,290170534149283657989895295,3451289534462810363714435407853691282778127569365336670065598951502978,2535592586705838546647901320324,232140323001607261410440325,2535592586705766480247299552390,421297581396596030627862052156744869489794871934255245020152378503,37192959930487828952201,421297581494720652073472207886935038501937755410574505381587235979,231610794790201124242658813844516314566846221353097257814190763723372325418128,3451282953449260635546347402696831767938008750923554739226440336061588,51427755753133401717286371447055669636274872007168578653959318,297423793991242603572081815,28272990841075550347263360724979727352825927337419147070924030881845130393,170161305839356538904511919130093040794,28272438079887017028446432142208734204267837262154908294858268356409472155,28272734691963934294847304887229863706709003848553510922526999938285876382,421295371660634732424476585950509018677445047859815303814095221919,421291956108049218277523026352487092424405795880811231724350911649,2337507670653596717378963682467,1897358343031315883979631887607722074912465564191373690640802394694760365655766183,30830500685095894941901859529307304,603951599262690981029455616419404348002791674258227064420366202025,6277676490278754709722439069066826523718940142431347586219,11882650236222268960022196078864093075414862077729817063932857003298512677385159487487454086706351,110354346587033774409510710776866018016647541666994,28272963882775191713437318804588139171136437637423270331514355351090017464,51426725808363558581953664051696897813971119706369218596746425,37635519740046482912442,3451258266662247107533546012555474908091304601982828307965367113135291,231609579934539693236413294055613825124672480922331106296433828932590457238758,1897345678823412162722241999133081003084555374283762356407596260489709511884846311,51427902773919505904504755033124238247498378652333634445817140,290170091013083725710374205,28272424586749044294692613975426968084997060967315887336077868593478808894,118395950399195983826317429840086650120174567568708,51427902773919505904504755035314788013182336713416055851496844,12550203221954890726381055878521356865830314760641843761474686672235474535884346268312049432704416,51427902773919505904504755033124238247498378652322637450032577,34677824914408852654940906058672647123114026770072078749875140487865087429,51427902773919505904504755033124238247498378652322637718926792,149212513697097985826152135737236076302846551103276265288823630852939491341315921654166989,51427902773919505904504755033124238247498821392210200031049176,38483145920419150096123183542601037320455229145234699628849439082241836953033343147266245575916802385737086350829,19064335859686402729709307434829731400130973524009331122972468473755727710430184879615]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 4289702032528693562953070107223382370260698224391168371332827621905211180588641958166784373924478122515736576582044347067565020316570357490509905440746513141936501935925792935011305441086184385471793765619006969085327439042143824235881550081939873856293730703911533832592732379930598327441259576002077766060890530964343660189649496769916776514729277279834400403219625125800159643897175135470892077154113732487077392037773537891549982776528071333066655763475868699590901994099501897908757159320733031298583757593265270697642188164852525733910411597981584207545843850578544040835908998055998282833404470909475718868149253573184345200655319192287017297815935770103695496568286279091057205087252889781482995572676844309024714383765832234489347617416134924646058354807974575146894118396272648605369472960357798972539457151234556059857005959244770359669577970391131798431032075329342198586786125694231460976465840705152235153008481881708933052636638826174420806889653089419700184775689081022074381727020957494782750535949727923248260570979035150571988382644521042859405662554573331302969878380196479032866129741729982870423514973536590719279434746832545927940110768177709888188206075904721457126981928770991072022217126313767162369884920322754626257297465303941423296892605170628036132093768245583679865392721835395349618410435074623909054414386106467532268032259194810417677351839921376141759159032026553104204701603294880530408788590827656661757872911384718956702433740304574491793056799022988324193329486207926038405353865280066905370226623344055485194168062101696537360253434068517550879730170562009599239007853354886081244346957915166057075361847658481380548431654588782204342580249117172581143060755225528044966363567208136649179562819992824072835741330847781643885854332286599469991112964307229213567904614042542019526701823965810077743506595403641620506644603964561938743774234559917654873516185369594664008675238352695609593842833293457589720744120089424989137282714828750929038485887121009350375605608618417452655699839415360936983823456843877234162525803683218984988216527153823969006326849361774253386758600123221462189399535385864403570090824190944340736563211452170974532399337463837776562516683052697178716044979959205346432806517598092642167917879682737068087156886008180499022280915730813552172729581381581639040659574509282457890147744008494623869050338008568487143115373475740188405754953937828315113083615566619659948317605257915100261096889492610744152475146142421988251495740360479305817531546422245649115711970870353744534788048414862347724309371189671148565549530562788590522500885078395299372760741782031043720512802559801922194574252593949375297198922153827016966837815691662720429555444838719874304328570112812859114908030114872281970122871641983507281076228995931377259044993630592298301662049716544896720681538046969719425356106701972520978488467303359907952986948128126197273935658087729943838183374196008094140528526006392860448334243236747224729972110989206175743209496952671630371456190)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [6277820162831970935608490604629423614196579425332353218115,5709671416650001093298491197036747552031815237,421287737822114271903676680792117335628268830272918895746824451655,2228553225847373309856448689736,231611346673723546735531955653633011167199336338824839796789894400904246244939,231611125993140993674645764574822548885239664016071551448099469138410383783515,28272141502371922865606926625012943407145570145141354488419736778727405148,421295974360406206508137993285608178935920049952554275557082576690,28272734687024206109205185859005861108710963746152991383823664521130981171,6277862067006916487256961340680952092494763032054011967284,296221952586148968490284853,217629966953473944232965943,442692152645212788898268636528783998514483559426136237812202518328,25962128094038380723412692422670138,3451222058932581874923427324344156422414602014856413718730160714725179,15543241085457471937942909207828190845166567219681442447059616564316142696970684118866,598938176717083698697919056341292748191572,25680714168521618995030,28272802091830602171446791554767581255785687941414567273958202697311500119,1897311299071433049006505516335967135603509877490068351776070108107737418019518296,3763492480381408793662777603930,51427755741157857300996952935294676116997648944107867396814683,228510151756182759500691292,2416744297419774144188091250525,421291956108049218277523129801650030897714636855678191788608632670,51426725808363558581926438137082455659042933323517080120342367,28272963881132700679879574548428528996241400275579801978241259247305668448,2387028893689268060276178302818,100624014069471452906141107529729334079528568024827901492703333751015016242460375000464827264118273898,4209143639198070324804252514155,28272451546695711445332408642040576354845892435401023770499750911362381677,231611125480836178981784987241666098914027279827752153832086186677644022953838,18499786111760451003080585176004465,696973397761173752458366480077894745864050,85080734083962077393206224299293128565,15543174376547986092003918329584586821021260569923379384463053468877315937089466316670,2198811231504868485607339898752,3451292825472219293153909353913759494360178594907161045422596334991233,28272842526811477828458443941678063602204717658814196408486619530634114947,3451292826476261220924087695031362596758658108130743944834873050969988,127326405935048126770909924769755430927169353225790142313220063032752808042536399369189253,231612340848789254014415490563492622544244385263699255405364275905490817333128,421296175129668834541027371688261113844895920751809216609904932748,421287737822114271903186009931966216802909465849721585453379827659,28272249347095908756358247537584941584678347740335484113775254208687552462,20284826335856732030056890752546767,3451251682433766847110933209446975608842520931727969549485356227147728,231609579934538047731855972849571670204493907802998795848974540334704417486807,51427240735845851840517947552793794882576308178033113656899544,76335834922464870059178807876809853048255870228139815816574943,28272788580585249207410532144219473690920723895998476602919224902654310389,3451189148238760115439303472547591055497135185436244675906716516169720,102810797547090357131433085845848730855356668187699563101716627072803431808109067202698966474027350015]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 57564010810446142162716878383100592498648764828542572501237120557685562691892522288745548495727585750541944092078219046976120565424687525657921513175920166146274914374242318119086839344977971373964676081505087973522029089665888909389671597657036429926102569216044447585969461775874523535467431092214057884436155850666080615366551369288018671993011069775877485961925062841656359051616745323363567895071325794651524829396607179693865225482113571711545475100413241322471876804085495413612115875656456116612737565520935559712922719376210776775823639425332686327895228550723047423408955530920142432989000082465446149330293650417779561714961916983801050128328385098850965895640341507494536201737111543636306310328295063118166929553781606779179646728255175087752986212404519570589125995180124591282387710062866706821549218746151178935348507026716508739559091397949690157345116339739089502202804322369946729791390483853011998858424032042871714769182451490734165944703149899778332796740299545254360728783802146422761963112675402025028646645994833930916886850989274202592514184913798663892927018779905005982952713406696821967840026357549141670483746218958892313758639773980378709448291149258906063819223157247222257373366659108516426903920479319999124173314644708582615046561804608393987299516824528476831893771152328803117728195325577976117993085000758684324771216728087710423564823495671603492762151085011690662717108683557252484304450622649383013871429260389920492030534710254834954914371860001372618097173832635512778902777572964233237664613840613558485223605067997254848527462457077547536465268291100639351281364157020954104365834256703206295165669825698939381141799855928534982261169618244477960823870720033838104951089162842531860350660894988663049582516345496094246799501103764478060783573919369840582886535855303038524951914115713201993445154201293871514728186579092320396195759989446942704043477816868552177105045454645323386612138681010730596981422901995578655806443606358418558225832994034081299962180690432581761668939623803824330415713095964875541556274466686139447337071534231548705928490595511070618179534493692934770012943514581888898135585068022382125556972297755608861573407474736702482727583143610237141304900017591482482511573608355959520908925049897563138586425499480425904963120011251783089751547115505316436863952839982225564293141264428295549005248075076793660469021581187502123768666523236679360120557798427017641562466227732240977319926230666350414325896243277471424749998442045757924853439583017659242209053452917952684483856295095311835520888262116461746780454775158858178438414612566586968989327162321463371322177861185207412058080022886189053786084834007370485393903762911159446570579886512421062473430395930129679748167409242346667493642840796789070844081701847826384216374783306137054966859608996234959895073732322192470367071148590504437905959213242849216611709918798644522007255541843096341186699343281673070269816467160861389554372587113316276885572075445083971197)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [3451189148238760115439303650953570590592545073450503256741356148013113,2287990063768978781201242535994,2525699944805182400079638378556,309518217834230865248106636,276871021986051799087102120,51426725808363558581931885978023219824573909405483591973943562,28272141502371922890204690473306205642140955402710012673800412356595333399,1897311299071433050657233848420190345764808220783744175315573431966705472715012377,482184262020921733909987896910160410218088723052575464422866303258,421294366932002286556630363420365624557358323509835254271340624155,3451292827882430173174765754169630175959562130483520317844791500388636,421291152933299159530041886030796143491891987347208540985832683805,36602538098514862848286,421297179686652785019799431087242922929393116980702070871984355615,275657520292919820109494560,232139881090439204602034465,3451264850086228344181022556587363288249618134894148320176087105976610,3451264850890285844598210195679953939678625154881759412890402026862883,3451264850889697366310517694358344334420199436155249817067483523627300,3451261559077113701768938246648998173548608169422417053016360408758565,3451264850890285892489792107787788337659551659619565393612346435746086,421300393685227205269937951022685325464481203008496858967597037863,421300393685355912046387908465512911345388278336784378888042494248,421300393685343939424974893708806986759238666546287357488650434857,421295974409556811660176872064831666793767349089607336469156247850,421299991901787031058991057372463834306703336224490749180870310187,421295974409446063815846436753075283804729943828353927466957846828,421287737822114271904033536279413051819961613145190617189870647597,421295974360433146002577325300423089821910172680328534763536562478,421294366931990313935217348663659699971208711719338232871948564783,421294366931963374440778016640868447554848118473960781835750783280,421297179760098829981678423632362766266251180599613448532331510065,421297179662070000103526898220338404603781075665167218476697696562,421287737822114271904033536271436710289591142627587425360126851379,421287737822114271904033503604329485879498650143625111910378551604,28272963851510605271382131429013500955181826391135352292257030752162986293,28272626814323228074286939973464304569132101138741919157942040361148365110,3451292824266819489782591483048106964753273966487767398626184194865463,3451292823463252468754771726288610311330480816356762861382941604755768,3451250036326607759307769701187668891472338305697121281983925489940794,421299789931014979757830230642613778331850531258565373063599012155,33649887875507965704508,28272734687026817898481528505901474984466220252671709491703572677082396989,421300394028506206423897055294955059546150460139094422336723925310,28272586374403227348327247973432459224743203994186327090464268443354315071,28336523029535985809728,28272640266322381499813965197517932129467214881833826459301306331179694401,1263255766827695813455123735332400299161922,28272262827069041390856839859039077685677405266020682303154425352204761411,3451292815628546686783239988111563194479361334094554866179962979137860,421295572625895141760569107799072777632624167020517251039714785605,28272586392505585357729072325614797909938747332063116544100450980400118086,3451263201769137117682723432062124250854063571262214950273105412929863,28272761658491815568159811306519078012500169529157117873392421658279983432,3451292827882430188140542520438076058365294817498258439121540740462921,15543115096425608774260486203267903372694622013983224426145471964950862996818105907530,3451292823463276907867134782611924053311391557927915750353392824138059,3451292826476506420210991746478853353544446393259328476580953684621644,28272262827069041390853843780236496316440924112605159913747516981771680077,231610462913188533194869521163382150810897125229818214956966797530136860604750,1897368294465841326041660640812182027152160371618444015766701943531899980011190607,421299991901754106350105266791522541694791903800623940332542146896,3451259913572556380562896091679815616198103186686551419436497060149585,231609800844357497628376365410585114230069206899667783371907369834226090686802,3451259913572556380562896091679812293128113724396869159918846359288147,232140323001598463169935701,37192095100818760972630,3451289531248640030059355633003455412895213740406543556931862245325143,28272141502371922865678780624402620601789422489823868533813852191791167832,231606377079349587073899232127805975322859007747468907159798701659228934158681,28272761651909797338874987137899168615163543099133681926895788755137247578,231610242596561967725184356740672277830371639045739544983727835407757740521819,3451243456518604852322582948221329601256297347862323372804291056548188,231611126074020832269560953730425194457852531987360228776320454912743130446173,15543100271420125671409626472076976191906189138573354588904948022973019370596496488798,421296777829506159138720408997469439894347283891437767107370465631,231612340916182539870100024976124048856011056895485138772554191015086694775136,421295973992607276700324667279604892419845845884056886233018055009,1897358339939009978218581699152420040713210943022379260059039082580415808315767138,15543241085456478046024114651205963931004886265461460790197963872301871394698168809827,1043083780656795673948338939404695290082009433646037967430774854006071809730194483853565278570,28272963881132700164955077006888901751874120920862907896521973103949429099,3451189148238760115430899793362667248049959238072311990804909535476077,28272680767131876659130740687156426964974550940327929797531050819871750510,3451292815628546686783239720469953703995047520612778133432496102488431,28272990799935927545509475774598131214634484214974152994852349581282687344,3451189148238760115434919190643068278574463671913121301705518520646001,28272141502371922865642858375391055396579309698045887293976511852668434802,231609027349946754650369045234650997270590007751222550451636497501967665772915,28272141502371922865669800792967450201533032554714232411644894393186826612,3451289536270713764175059985366486886346555327268453502446907459811704,20771713137714435128307309790148989,170161874024156651538598299407867459969,231612340916192411692142339303518855127695909848918108760725436432171568380294,421295974360472057022169623259717344726896410999443854311560755594,3451292827279877452421262815792240211398788039237465243338853758450063,1897358345019328923905565320795046767966921281764578457334207475809883900928768400,231612120114239082563625285617379289546661388021204485341188138888215603362196,51428270572849313717830762368153848142567604954168646757169561,231612120114222625308340608234492365164055920274282557871199266579808165214619,15543204033797615251385695973356092522961608588871002192148948889878212864724105083309,28272990844366358398481830276842294742729487606378154904828376516675418623]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 3513890715599004317790900284541740312071151245452875217347373022535296116567716521645469742175026063160960872484406080417166071071678031894126031882895726727691939021197116730507238073356393524225169560724368574035638347772276657006952295090824368378258755383935501185372758406099590439544905961657761785924793327405246377736891142102836374987664617855571347659538555390114403087731305740983330956854984080967860571880786716102737633920785546835678735397876300054136495154353137084321233395508943888417923167523155484998759673843934809568390596564012905878817082471088503296608963246628355811001548214795481221763918768723161966239313362882388238006252880759598841975224158858393468434947280711585393606923625094733526203426899486257635904964263926026312983370278262274517197046957949454726214108398844391965564735257838955548667879575763494265418074687282950545156252427483541718497137163122651148530814099812886829171392212592750610261971494884272192735481758463834334950408485304857555555265349022593448094739274075290319430794280093302233807098752491846098886369892511340516411712857966260021897758425039905590315884422070829500681097814081470670573391824459926075944117101597911030820709985044145735510520824785634399993902359441822355610426584661839593421413231605156132560027499643573038231281700410826435868668443071955903802481130497845662325840199675900541350459466851845204002070459980726004991406170421891566595066278224297275507251389533573971306367890153880860709397999413274003338555301328919685714240559367837781766122976297687521506439681221426859910913220123392628384868354041376395018315344773386504768678738593309783712133930022240426006415574733967365708555980687763095562345797645447015586918167033229214624802281565577761073395199284081561653940783483833047492761755403626156468701180451069597041007836746204776331654833752898284854736088968878820676895601005744066681486689561117216955689510102295150115386582451271442958292398862028304344532768005557756689993186401775010154731276492187565387644902453906229104448398186696038066336065706831613679640694993816247022870186695403959040327799311369933841945759646559716564992337263714539859216754047232761389645371950046839991722913932773023668785408044583739688147779122067067981546833044469709515520263798485423649175834004344597048919821915764256140796278079480716964815122515612986732741473533227034385027235590499338372101867622695847589259958893698680960552945118830539055913092537887874997487495640493721603560778971792675793275617862333869247812825232101464057469950617853645421619574711366904254681602126077769137825825804135445894717511106892654604917920776842891470151810417358652365238625258484408686658498346963416905931943415755156366144570408849690848731532037949587368374919829088688134058193113156460136836995554150049789660506161648858148794607538151376633395666754934685122029890623472200050990745704915212586537683391470433478962775814360792649724800068221477163783021909978279625171122263505285003399182145188253554083188504944987608453103666417772474771762860344918586563736166522116766747360568760757675477911022040073708006509323522774416545528030208009956705760140355076312630202017343984970760827507633424413748389361555745697211779070428180)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [421295169984137736258074213730487416935587122364501898623830112988,231612340188193214120987049835694504549394751779961935021005166859088758749923,85080734004738746006905368801891891950,421300394004082059837607000423107962947033161019016653659857926896,28272141502371922865612924262669432210513740452407341063382391020737313540,421300393906002345222190113488173753209413373267417349840107387844,28272990846016885912332398293911953790148867170817263519609009266673236991]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 32788217844293166860974865668265054976728336374022246487726226778526531675578210256350923298959675656381826953114460698112012661271971716988384141559413341427590616446112774208085025702716959448148041600706484458816944368467543806838795193829865061033410116459009943366962123869098985481736020497642552676805250597519203432387489958921253235756050505125484139626236443066501308755411765249918014409859099111210120157231862892601374963532330933600444392757491982838757330165934941521115947682197432652815974248724600578453861259023888603014733218459401944478325271466530665018569280854844789111069850135463588506723493001859138477448318395794068624607435390370246358015674558511523586405487824659606718870234116774116369387753171374178813195368431097093948334244728227417709650369374422615991103438359945181753027464497895527710399847589234130914549671631739425901146699597858548456970856455256846300169580212566677580466560820365975267721205990196495436793590871653530467164540457661034484741971155040866453758591155699050432438238447452238213487410158894151386641073519021687124952386368379679151344442307429757923540071632772612712096855930631340295344995197801409929629801649448923768222912757784379341502274788673449676665123016691081073026249671624082505438136418019531247409195792229660685465038953514440207357123784573429034070176482760134760793979845952026525755770241145987758542206585663857087677089053284233918161631438165796225867843529625496513935334096342378981267820779225422618774382287945474144599477039980669240966065121807169092553667125251832797225555666174470833037121095517409191259637819383830320359309745355617340650987133887100483558765503130702667602434810333269924486907252330937695686755182405579106292662139678800182245532119662844116388947943719735248442988033946553726681838049557874291194321942718061271832400865456614183316563514757183231950011813727754130623063201459787346618140428340816366332590859924107958167259043645961766068723134197781969243732932116055811755860183204348513331257115408343824245874634713494616964154325716750047918726522357498367539508479677865781355560682983807670482099813620616619703280485055959764702291113079182427698107524584757706573886730217974223818708755389852145828416130109386688578465604885557968973118387545204770625950026217904590176914151004746179064784001621093099999883492010821595384137616754161575422313196748632516406416164573164189724135204771570402183889654603198685533892036389394014534724459319883019542024268161827175677305667599510280692773506042033459037552818992878892240584762806673451875541070352114387477615653564345029672032692422233269267846390250739297230993669239430252019347847356983331986362759878699470750649394395534775725772522280420226193555114635219471828498986665336830092857578281286926258990195223991992287988679464)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [231611125979646208992077578613304368037973225999883039819751832252728554732558,28272680767131876144203258393897966125983202105298399355264368599031528470,2003710194002016743724296324674700803750937,305894244352561382026787866,28272734687024206207293881036742617815756231795064898662963834594413427739,6277865060162269740946137984393776663324344601786027785348,355440572648303922357812357,28272680706242583166594961844361786928104597317942319126015516159872777358,231611347037682826742065589887751610769609722492568964912367480019981086145684,28272990846012064337986050986040287284281967030189207341731648097490484377,231612341010530826838495794731268187060054252539818282401365584582975491062947,1897368297558362947580964797803476126460341390281914237673332686742732965601000619,421299991705621615517450776124242452538388954826043630841673202863,231609800844336105667077910614227106058225016890488395435244634415710627871923,1897358344798419115976611255857842372630026524841764593884924778655625051100331190,231611788776469857700599241116543083590955483272057422722768241031941805489336,297422760919493896913403066,28272990806519954668037962128070366098102844568105768705046124128867105984,51427265279720844780818011577073726200434067451997294693891265,28272990834493532485777465998663946473846888197374218697960978862879194310,28272761640389055897815688731185514139385120465676062838344278371548445895,28272586346429047198531377592120483065257569206527909889647464018183896264,231612120033334557181451276365851483285380989768259308577418949491558610025682,3451289532052280697675738456833950948680288011399152636377628979674326,28272141502371922865606927355986845757802628341322798789228378142197333274,166469792717371357906369516456613430739990567943975226178982026580840724544808,4090226434055783284502411689257,231605383187430792115051948900244061998395418391524631930961714995481745014106,28272950305709053732168601210981032324326834224063541361492541208551406943,231612008904368568173925181120356616817224297217913173035483478362915591339400,421287737822114271903141239660850224175480282478726129010955697548,3451222058932581874923426298504412168695253177307676720458919316995469,19064335816264037941446226466222118240855074218569764180262804194592486911969442545040,3451278006087555324838076767447752934509521255737401490273950041030033,275662981610126310831701394,24340010744287881575528233089514899,51428197013063352155165560502882517318654280826449744538582420,10385831779219303918521697246166421,19797503760972494730182282032627094,421287737822114271904211871454293284984417358031077449790827969943,3451289532052452373094179675430357199535928234566042390961525662072220,25962128096456822802563099506818462,766340584351430235260859538657342193333673759249710497,28272869439033691438683146814450126504400909956751898354634979011353558434,275662981177708172392676772,1043080796717332727543852364323772400356704052641726200740501081363245562003293221937778277800,1043089252487465343684167835398453341017677487574806643501418318571385031334415314476154142124,1350392646723048951787217096942814128356781,28337333719231024774575,28272653807186615750982030572290367586565297713080083402892327235093970353,231612340700491445790620160765587851031328288890514868800344852865470355127731,276876482906948129599929780,3451251685447584909580038163651420795595904256404757018483395799727541,28272963846570876889643440528634100776236303927174135358047443263130353089,82577259591018204082634881014313075386681609594021377645851827020025067663889905136122727583157730757,1897360149190404311284336108744449386560798642468439166050753628238972552253717958,28272640266322381499810966926462883873511062537562898967945908888855297481,2476175087612057426159769206218,231609469358290464340589715726134811286559111499998648095496463900107402034635,3451292822257239688118098712579412502491038489469373240261603457678801,3451243455312714752145470003486556668569953140952329645007731502267861,2535609513880724259929802685910,421300394028616954268227490602723758547833117781636410158081293795,28272990799937334253876212690884292141761658548635477333604104885039971815,22068054008985422447789486073200104,231612009416647048164513785751809729365012721837026167631022890806016917028331,28272990745629054458128293211414448983942980687429118461030194409530375669,3451254976455890322508624286091865160868267418738711604951339312266745,1897368297447395747855184196951071118636427468551248409628393289012424476705865215]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 247024419327951889260973503066227501536121247645066826363528147143213042252262208295040671769319362572401468155012942702218028526117867006564496393209962622497519529040983668608629123066829896548746534409456177100858422757374473485773248401696994816872948237572206089800251174958583355739481426024703961814679621876803463203761469850077130149868334639590881607288599228021138817506653336311841039041062659751585206488138184181686740366736920370785760144274588302095437623975955043014692139332530137492750986887389940748738964408879082668511269292919485292851457916085237329826963511885955683671152932142066612724123546685674979035431973978145982358837769656439667306669700666912586162596535898867452847510850424870142125678570974605417841278947288250423961990977166557325185186093998005697065704916280783970601499940310447370023637292925447272108626182715655811201369383843098788244016873876403792600536895171983964494066330029348108267021831385474910659213804409306377015211935524352749155572267930215910891473335166109912968887843597500036376292873972029901234269382777441134818709154391151947302591974784825293462264034979128813380656482807016728729694748791468468564770677517130801175144420777910604941933835061954889985143160865395506814832284797915620819811502769560865161592218237261332647888160096625762610295635523839406463540692208413754791853843410167045914507253231114760445136870437185047876153936144999788948936847748639939236953338919421582273031428824483910352017282417516790404864679728229370112274490157881234396615806773965400091248438401249513204695841514397903072700041899357925269087432922992050360331574383404330955786065421153744677251976773658033279840079562768993117947869681952399681731090993382111355145593054306700270310104691747453804768272647207374393771314683609679341412309698873962139004188969833919899450449169966929594197950033910899751065882775756086277148805453186894490385455350041590434349418629179602651604768235810662541627806179612697619637643506054148213579345024314169974806875724074301998597332088926125012901926469091457393191791431905366285344269255870052720631391927618675697323747915549797789189753986038002326098561627027438129815476607745174960600040031007077538039731050306867539950795014627433045150924065073503333911136808206159990592137700452098428263029625205870310045511187624851594476946796349540247258136469141721002872798115811515049206179153501646629552940988236985703309026057513814779858647738763410574075078551066146779735844185424674567044402526943926283020158777192636809878740199606483875244624100302567460450183974209388527545360685133373027038535790017933238418005150122387343130024872211131264524042213820451577860773987220764648712897126686375820549110816475359295826732825942413348817012993045907935884864572292272075292041191244362224284964057334536619654286253167001244607703670056991434914285850493656868984483812741881560795162815410244726588733920195833855791376039705345922795640605965449783921541353087780894040501187589252715286216738087603181803791610404470784574019661135806047772272116452)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [696978712644490027189555267222645334916609,1307904423212675115511113014872631819984233120919498363205120383267540525090530338246958202512,421295169984137736258074213730487010980379873631055465050860339088,421287737822114271903676626326333809382390881821836304334831665041,421287737822114271903676626326333809382390881821836304334831665042,1307904423212675115511113014872631819984257070181320080017623474884473415415337825504211124130,1617094920178699613009144845338068485390249,1897311299071433049011126493157979750420527744402741481916984631411271423594119167]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 1089716273448755936826664030159557765409879896377722016574940038382475879381879803387209468008771990613445460988182977877033177480441725507524997194297398781059836854529950464331867339410994344491375571701448167571333250527964147411177906011651492253882002952048711020851926753578896806888155702887517467611988929770283906073698266197373280913731010173713858448012058492533373965761974362424486543719101156910463458088019022384056716139955712550802706113561573433450199530645339373550715952428068611297476071352669979681781174715735173293467175041076674756237927094447302142496364839827162394877780781702849453750584425312250822766078665627155534013246493885806856356513480224652084755771547882870763104053860975712502117404511756335005815001020628619229095518611908817927740749581409906248615196136516008988222135390097971879123034150848980950565178476576318630031492278415583377008165828318761190380242347006137642225634369609280657114564570985362356660731189889061739871817298889624460765741589500521391231057119338290854115844852464354295335680472370353337942711035612437586462578263713284196280468339158348807692189646321409076052853080781441992246988111709913454140735254139213839329299942696829150526222817184502619972954334399237288408392031710967216618189186459906956048698360105592486834714818557308006737418826502211366362745341475381093881327816973338841051427103626954524966000232403847425787871593948338099129653823900780547605927087215003024587557757076649681929514071623647754781388702800658985528431005324579115345739397792052057189390516350852224575592580461720415745168515533424096343109743540967025997491586950374622034095785989723386574193392432897389708997992359160976722712435439032739482151023364246533527591313695977148986995860272536110730190142521544111858064974286097365916921586144041506994275331741707282204100124849552724799235000362487616406928654131559188783619398050313043029916601076747358752757294022997537763770638163023665748395520084542203807246220623007973536505397777609263528128972290142100270030607479705892329277994182420556657145757442695105129352695620039327677617528732794466547397725569110588081010401196413251805024547870579389699168534044440912282826706940186377778107136418233496782018053752598916255813903302494074362227575188215864267355005400851956470694036979094198415144065450019662562660672433839628537065818183295534717115239383628088975232038165436766433891160394362460340881671841087519428880079735232739939989446849790327025528194458760344859346514862016119328549961251756830721098772122236185761790077690576013366412556200320900750168688805072075869051044055697018364658028221110332295379374888629460776552724710819772987035083330546518485503216460612434195686365410019818466133684788427980212440495035118758154852748314604652782213561741203535828)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [421287737822114271904167242720701483091504667623834568287963234353,51426725808363558581926420856956251184352149008775641845645379,1361294310536137034913070859831979495014469,28272640309110522333615652727791364446351514348499940363206059271204028502,33502422112677936676953,28272734691963130188235192470884081595532869461989259386323307651527000155,2476177507677936498795610751068,231610242596568550145197255344254853412340140971996465330421418477076935524445,275662981177701579886313566,51426725808363558581926438801696453551500869775429410380628063,295011698492808666714128480,28272842512001333695873510147671551882419636824826885784953204076944212069,3451250034318057812607863447700536790600517333122636716804505276432486,28272963851510605246862202775159279221448273956730405354357204797225353319,25962752021863400147132925537665129,12549966893952766648325259596603026893795647338873093955929709912580890528435879992379512514035827,1450496941556089141549904213061288291282370808023595971264304467295883721847966643678620041332,30830500685095894527553097061286005,127328652412745164790039340215819097297979935587293485247920886042515411712607173429477509,51428246052921390748248514782971890046105165172594127551250574,6277676490278754709719115999186302957493794088971769659536,28272707720496525065558228892293062080509350615795672110042766600450785427,421287737822114271903141381230942934973256810657002180810617438356,421294165647860074389151869319132535097695717008727744607207604373,421294165647860074389151994551683543975652224704458025389731659926,421287737822114271904167242737981609295985403184947442851645538455,421291755240793685903738556364030565377105366186221775358237524123,51426725808363558582018998263954940389439873014285656661606556,15543204033796842161420231147950861396051469605189372042545508816346310243704909512865,29856974723800044444341828588978338,766317930942230799524879766355637582348502009161662628,28272586346429047198531381611740602101661742782639678897137363296011206838,231612008904368568173925214055661478692326109022584312852292831752227235742076,28272653800597968142066031681494115394054266660412370266628076517459411406,2109678340635981235520505758159,2228535091959916952034807562704,6277676490278754709719780613015829517194194856947876282834,3451254972237677956328774812766980777192145342770100378748150900769235,28272626786349047924491065207870434750647681074812783476563871497353707990,1897343869572300914033809910327358361579279354316642159381251996389863877399462365,28272141502371922865606926625191409268400089753674550617260526873044632032,421287737822114271903632024835936504667964404050981584850283577850,45397328629013263611098983454548124882309948122403180002488169048242214184918730928828409975999090026518447768063]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 602529155255009093789553203476253916987264851371709413015729899564202808930420316152319427223485027822466455753748189611978268599036418861292504950775932534353199205449837872562419652962907816067724988178674057200693845122543525967989372995187858251572104459288093789786282598194295264694551161966898397372250798758124496970922492551483169207226992126589450583145037195476590786338781022210981669576529781410881934368883474517138781223278960907214884518052714395870051589520008121771788441106371422439335421833046891654469993101520911321982673077740599883183132296953334550165549431944930956516870872717252211731810022960812498056462647841033319482556787034659013956648863057811976536752813815712229158400915713567462055098504081307634615760399414648113091330735171488457260337554823038072508091600008821289438018653243725466752318373525655656184976585399106960617109262796072779840278744023239615943559920772550991579936027745381024281002762713079123885325290470637571075189248883012879614945626630298570220624567113340839837099059461239302965435164000485867908761885641645163942990001629299075253740317542319972330036791223575409509180694990376614527381899029974800158527890260568302896163800114961232498331842058322832736044963299481213849115018756042156058288958459088963331001965498417257541804905505354344436849297293688279903651960256267303933092357442465714699261953564736912837533038850939731093796940062828448333778486492613767685053701655372698373108260272554324855857728362801434916759163250088322454314063000193712763587222410105685233211578036882619664470633587127344552071023741046221331335128454455758017131664036806760781068425554306043430664058028241640671172929134908829145585627207169805147490364862259780691799191101471080121303535357386642127521059109153770449856915195035661541702449061914051860422621931616819410398870469869087946839782496720338148499579940415093900212561663507232376007021259409817109952214909660437852373671656507387048876645301597212396578538810222802391867381016694607490388309514402237335927913690908398681548493104981431590068818230453988772383121357682293606924613752402773218929927165894580178333637015211395047341622428200016104484319777624577498912797682030987926344445623618679177677932410503501331845650176072366968586153456721225464272590462253694507685628950419930138039226634952858934092058996452793275292046526144512615165785063478338861908127254836379349697367345279000366015758385675885634042082182886160077176078480663805317665495948280772120190486490012300459862590678261167621057641713146354902445304638377825489508454406579726572539177729111398179127104771693091573582950503960061199872189432074803336012565552286180138413620127473072404641343451965800311245642614261067937197741029318917597679566922943379004455240991759603664599154551931154708389387493625755397309260333389604280998855449730124113595233414468482945082873635523744555814920758983478331282508630154418805970899958760693108607919449750417566367299584847252247954460296)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [51426725808363558581986331156730530296946946312095641328075333,421295169984137736258074083050757160307461956877214098090846765662,4197737527589913192,33797732176027418018409,504138301841847987960463979,302267762167716857762136684,3451235227187326379518137875377746963936297683517698442391477923791469,3451189148238760115438938587754652697441808368324946065121181288153710,421287737822114271903141239660850223898181713678800938635579671151,2971192717808579287289579324017,3763488853160561473494902555250,3451251684643306657967044882994887133063255044286373953720127396954739,10142413177600141777082515439895156,83086567542025319474326799349143716469,231605383187430792115051948900244240447921125538272065937504040646524842033782,28272141502371922865678778066596365647333301203177281835383611770197688951,340167534276118695979605375389645920722796485914214380095999656291702683255416,516739857724667060795242249743865095945395783787836417598614323835,6277853103252133148303379015546133788155223498108364571260,6277841129169218496215770172756299343648443457053039968893,766338026723564906180752682208884939838389361367761534,6277853097406126598979767342731394457290091419484634399359,6277859095408846205005343650653947924915604087431790772864,6277841123323211946892158499941560012783311378429309796993,6277676491009639349195295240685213703151852892455702020738,51428172633814096253135353944964883045905453446595481943065219,51427878370725007087225719386800128983600219465135320510939781,51427535067788475571964724040662365074530177518714456552948358,51427878346779764350415522318637325588095036660598425123209863,51427535067787014070327393137744161389697461235694800620405384,51427878253990852050283033265138834226136681674636799457542793,51427878382697628500240476092724715133212009962156719902999178,51427853823857955098338609011542498362673714591220397325599371,421299389520678839734897566741992435377230739167740935959444112012,421299389520726741181901108731382142742031574574942262422530343565,421299389520726730220549625768816133721829186329729021557012349582,421299789931014980855116266174492271477363588382792823693261587090,696981374102634751138134379108430989673107,1822452069463461726426405323446,421295169984137736258074083051421774305354414813666001620986938197,51426725808363558582051665371179350481931914236711544903091031,28272653800597968142066031681494180734250971687796330008453350484421821274,3451189148238760115430533035301685035471978813090444196441890753626973,28272141502371922865675780526202796943146294913663950361430143342015333338,231608916922005206001348479202899417629191534208373602420053404213483205477344,1897366485214851397113230754411449620266401171475580407131128615115350415890629615,5162854149259338297099199391590916352609147160992939065092031320288218124152208097385292696736282410897677119155727807327987328137586332434043823269696311018495]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 2146621966907036798283596360187891903655540876506875777896318359898474146379709366941291643774786431035772829815776760615946052270322025324790416536812425465390682686709509462343852148828284212426290708476908377191500336573892484817123855829787094403321769778604016531679067866506818869641553697898273756306234501380829766034720015037618840634406039907535448702302135871938299858484221899792656451710215096947911653169165667697956855941961167450620430649742220673809961362943789664531355234563686233132956041317571117207759326396544626174745226309174716371277033405132192423406251218091069364826666590357330495722136338737091320245017197923952436050844517493761427472831310570471055978903334488638268663194987143126580302680350285150561008121943651675185846357876107524600334106961020330310241677897867298140503926266496400254285842592969167182549005629006446119553285965054463770834133256336985063354924661315092532885320557375364431005298918875308714374001846136016277856051768978317540048426212636556599003006066308217783485989083340944109452719920532115127579792464928768486603995523415025755665643054658316346007401069439956441793878157651339348455384170176795635696373391324234579496790284840142827982336082535049228888129823905814616183378204948119289520115542276913794573075034809917597310540169314992917087841886827024922853345719898452437300962805892886368320629787653616028158050458334702885430633246636268226962058988541462313160949270780094688194188280773320520382414055701121597223061690498007367867483754481800437797879850446243423370380651244593530391419434627200279302879253973109143019798559149756538561070891471005514528063027621134135671859155303346894584888081831376726866988273007048866682980267606110897892093220604207180235163245582558429825839913126266553319172862326393743497813412260694680796742639765789371631976234919176426886096058996790380849870153726798200422269826142437257912092214497432646776033735721977406287928696847323864179735451550750696646919636542400885514243896919990448018643661060498077956209852209032679387503387882734756486321698947814331692350873524372466327132829213169708950467641948126610721658577209127885260779253548975179880123960937564285859909894794219068872593283580668948947868121265384774852153863416660783599995579422736748819081963546036855902227299062196040182564559278032736011814058183126889743766485452309016324427307314308695168309334117232472322377755362589315288470478295487324934661804789016364551877936687499405939531243393295230724661189543340224466916461853008979480830347265898145968173959923131075138199564410886738559760819827311110171141509483833692483681027204767112156152259772920292317637104634145790309299111586197469304581556651899518168536217392804760539471715102221111746362893564987554433958910920758485312972536373208606462035444007933946741557829847280431663244614824901197068638388328218863673186828630121045738715934411537268171349398270061901011346730680061632)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [15543166961330373139259529471818799755345591776423047889123437923523642414875941454934,231611347037682826742065589887751610736942615268158872419883517706531337847897,3451243450491827050602340803615739533056610126209388209423261374006363,1532007232035601191558897487561198730066846257523598302955035875067884062571242080751183611126,28272761651910601445472133777478682280456703538526840778168379141675992437,231609469506557006370784329584820383441507112651520563369117192765419860444549,2193796947981224563110499524334168546265149905567600973426014088415591512713512340,6277676490278754709707817236535211615911333810249332606463]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 655293538011378659568319308125504733998100669035252520924331762176219867457100793454286673234312389983410108711283028850156997915685116097923088432048179305606780425091949050609039897186952582226477692202183475247851909000067598883014181784864922657737587264191656611357358620820121118470745929319930285323127220675823071210682028984485474118634652161786643982040128075091605457224366205434133679296343371411710146310571050483817256516250200929793463275459643102642044671209949708959136304135944370242643917259132570424001115619941957263182532280863049482605994372425028440926900808219673199873798740894790284607149876115470295669009693661877586816734073242197698777201253613062581195630229520588393802272287089134039590207743789367989983567749972283343179318536933060207805322736657259616314978397159316470582350320481408939812759672763090440180196280668609075806461148465941921569854920735688579005517039217215284283674837714380145882470739718742923097674986902052252882144756218899317669876909021319824242368467611147751770883173463758558625592024312056785331438666723510120417857445195057666050679391814027822712421604427891351600407773942129353703897440409154558791483131564691081011954808731737801093777327975017706536293508574528560792663404558045802536756579796566436595301637914692590981332831365271830614302721241435283028463772701255720237243778021337143041071472900430098658132733736741758091532324052328805336310847161651017605492471729476506155708694042685742651602169688965211414136289790854942142381504417061542540795583565365623817573184216413878952987161713655982418666020355658926833611437303016370118694905621940364504219700832120948995065557280942729843538252699065470256789289393196918762444037799322175608477795685949329402923460513572191618784695883905403317656831529519746548196328609359784630689359185712134700782185959154789800837526365643047161420073655908501655195113815946861204576839231287154950035558442285285430174439744612698864813970022775438096352923103617150358792571193692714573507057785621325051588289378445050709458790139794035611033666496099138381703123779978355346273691490341984202215503184899697951812090899776259413128574378937099633566313730807474146394306676443863913249464218956182852107022706580445473858961771231128749854672844404567600932526552596435249582120769042444884023032624007290954540363188917126506937373689670495795985348493437361962300143142531344136839697241941130632278897668075706904237180109553277823987592713396708281747642273035426809408206651326374001790400367395299714529696286528622356841907220796064014935186769921922153561843943672028045301215074608202087211949078808416255070653781777974842578568949831186299823243140613017199712492316180092888828684639336569628803574884520677)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [15543100271420125765731592599610492370991138890118569400492892643568225660196600858276,766317930942230799524879766355638320236294751095539453,127327377291729034977708968899140733220259565718170110869924455066768867138877261488146177,421295371660652686606715786760133421394693759217641022031402551042,421298585855506270340211037922996109127740875113919179096638015240,6277676490278754709707815045985386701524087371716699277065,6277676490278754709707815045985420551447036581333053589258,31585842472061858651416873358814948359432521646889772189479116288794511115,51426725808363558581926420856712258147114421972617447730562828,51426725808363558581926420856712624578576009372533571623634701,6277676490278754709707815045985383074598928459051400021775,51426725808363558581926420856712525543372866542111577546147600,28272141502371922865606927355986845757802871819320158593628794987100948241,258751221531130746072407026555412056960471217331321013776508302727967586961170,3451189148238760115430533035279899650070956517410296321919307253073683,516739857724667060795242249743865095945398201787175704633715312404,63078595913655647069731719939436617532071066434438073064179477,380875690648612670933204549806762584905158596942837612607065703985836882347799,273225232685795270500353399681498045529242251346286330928212010256861919495960,150207160570097733723043480221742948901100088106335405371452589222408830306531832102635289,231605383187430792115051948900244240447921124646103568755072478295426899920666,421299389152879909927039622910042523738535888137599337454995162910,28272640320626442445617686122033229256406104055388338552602304354442463014,3451250036728808157997502820117764826512104786411621466718699498424104,28272141502371922865606927355986845757802628271948589745055025835390748483,33352689536840242981000170859557866885893829510044718130867236360946239300,421298585536729229042761378285012220233813383527474933459792086854,28272141502371922865606927355986845757802627905517128748040992067046131529,30506011840789780536686222638892875,28272586392503777478860514437181721728588844074803302607411129794373797710,28272734680443996224667564001558716992109289199854329137797928575753963405,421298585781937495047318738863930562894854414787701749878328051599,28272869493341971234413096763326369184601268894943196403818551192646502362,421295974262326491892721106350673969198300262200954971737332041707,51427535061792299595584555352254581940309480554345941964343277,1897350202725338466489714407230910377207766776274903341825625823847241840133064703]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 2604598814355817550498603730265024856165203178112158670863308619097524539521320590824287904257531151758103771956902506467956125091918577601797015313773564122156354683100454834190687528303476251047857080799728009980656685655133586067327471983135997796782710917700984701609692673951673854640767194321501141468803094098346348672684515196111454844744642177462834320862664424100118559957577520758338771736028454335000423748244386250849146860128671764650397453492250266812529164945881956973998223900357573006732196002335282630076785108386262034845186860780039346828321331681080285955523817649327166080189959119171135559945291568371028536948654547842956735205253909733450457169893546818105596136651970093514367814893671085633426748163773862163659057473972230216878494739158045667943116241224547950401262710458990113284783801817691018015961880222826384771030922972767688162321926168122679721407902799371449209094096096262669444494705142146389839392548172075218954834247304193771113326408207480281540949898059442814380642661685894989032074816456447565476928405690976536660915241878787083864084111268598530380666879703456138792719766062013352750236549219212301829642449576298389392215236872998099620267067782653217593695045865897838547899960813292890308199765734178789040394663786586570692505454938486155720503771643534125244357255832849923341728896261635189127318416383498731145844978067653020271238719838204076513583344072096878732469652986891647482311924880604763381688612946276838550286874643392190053815341951777729489432279052409415915310593659375282238354382661958794126674215293156900452593108714073703253371521634951468255683284766853647362417821484092908235946889623549454350197573520598889109167263265964675649673335770531916217339433475805102797991335487600846850455163644368298453515594978375075819551023700559679982871301771064945658004381450262813172362005987993775276328064410333147713446395410410680623771551271984278103797755637539827601493217541888987147773495928738460609818667904058661870967615505774372732815443581007852147568144362391275531910664534196237603560596024392676818182134031163910249885120128103600962746235615897920644863037352998381410285160084508198356330122264430119147537401921922281413903736363716605987068110931660340958599323987461054516426701685953786196844215985080274344590461359893815468989938319659358307112618397206783664742953795639771682701989608791867561395736792988893574200659940930384212455641025988806473555044575306749940019378541569989614692955778682818488846329746815579690006070278474948011354427134109432539298973236851086821293894507353529847481085931454352858516457919530045443336214666619683954034438843259933123760186813866175720671226891988582102719508185156448089622239214641256482358401871649396231062923534820676795995701717339679758328589637601359693147226927870603560120550023914682923914798716903872831988149341612450021919468404334076258659495369501253797876698)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [421294366515115606762936377407248508535864793481216119764627671106,28272586395794786593502926521491660093037632963133193117663946251585767703,28272869511444530209144180697208263470660603119800357632806761411988867356,3451250039139264264243295941874175432128717500088801757044798626646314,51426725808363558582057121855590978613903062892762236282390829,28272141502371922865606926625012883486873259245714557135759909562901219630,33352689536840242981000170859557866853992195342017924434886332389247207728,6277676490278754709723768297003187899854506467038120560946,766317930942230799524879766359273361836483660498782517,28272141502371922865657821592879029122848234612672662695694688875101604152,6277676490278754709707817236535211615173446017507399092679,3451189148238760115439303427777319939829630419815653892099000069573066,421295170793304362397583335373615482604353748718169501521755425230,127329805976179490961240553952051549201707204744004096140623517946637431600177810561747418,1897360154270669332140466538079931576394124840208266775503711420440595642933758434,231609800844355847905238870114323352832795580327821036979498797080538550553066,315253630766632052453345435665027857168545693022816053522808977955868250081560990313174177398528891316701964656888305,1419774780039861535465171239798977701629326192208163650604087255518048501765673148585955890399871463988279112395662069529495935044095]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 438496485823004647376350629281630799852041324641102015223496401430209047371147711043283825949122047830003974904367937222450955422396485357426826020108097262628715801633715841138448631152111750979183233483385841937708091464320142990443937912178205624857441236681788473030070414171346225141586796955762100033081988428249777846591385222248515833982309004781948754186678218256622617497827284924030915338054514078833139351921751149509754891597887285176092512046838989460826915017003001223103670952853120326723578978985118283850491893039590305474066880931644603749072555377637374111485253213492745083614886912370312713420047776404128846609170897970041798473346102423051923240482904188499812170081047376477749037377696059510030381352744057495412003967191526121546326307971568936191885716534015347040708827574792791112008166617051309349823548164333108101319880396827763467558787668493763764471690109016074441836383276877381437231948271290127383190491097276834983187389988486315639504711930329720292783801746755889393662989755461028662325749261780908633949473807967208771110832683229128767411361253046675619346488697391888301766666494360144163848260076270139773573599868889898969240513151155234131734274654917911836210127417232368992083149625734789726430616946156639720262789791388379408421658246916140041130611479667850367095906062745915943842330668195404054649953972751135332023115104272629693187977873269991582414629173952003300901412492459344764135539262151688401632944200172756814519249074998120504296502603656741656764854198512840635661023268070210422008844402465696835091523092645355134185329828639274936863046524915775793000869707234927756751090576023228625371763932694821895256809431093553175355312817373927092771841374228567215899961555839080712510922106992002467729958823685023853834597528918810718792943986543366704514430641226533980932285412197337315547938587820319767883471678291654730857323448140907781061279707639636772422321631719786299709880670417692383537915976082872512382597416780418749738949963123821724649136577190364238708583310835863931980794072340782588581072273713514881403093723739866896913189129555817060150684917790316599090860886731706852441413901623848712532308446415155435690776427305672899975680832654956182258160841638205619153201087244784742306879347713310037578745267996852876487854682033075994891844213852213123674725554643265714856061270139042616719491103409274307395598871615326466224823053660063418986559055967166417166720675390349788529402080184084342483237619044961664797699850169815561990915316525095507567694829409630341338056922037869942987468638904546423397087025459046535295694359737424826767926996335782279444328577977230571403071147055466968782896704064804297207561827460124378885081080560358528462322175835943659005698886009067223020477929392071157947686222832184519044174021757646206922334124)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [93544669304471533145126924603959665814026124184556]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 493 s29 18944 (Replay.Compact.unpack 493 18944 63074074648052067839639756810854308407513515886646444473273593539349585370952320596275155026515777978403366039284920600750058872442946255170287390017686118428328166940859206153740864788226584810782299596288903110711110859154603867553193972767580110883269870911659910703016074884565548835909840864574337344869424376375182677566456256518435673159661517103813458702830059218221587965743441493391399742572216284244976203619895462584027791088021886929221081452080520515205160154655998549681715743067148903619696788713103028990422541890223669926085714111212789125076027223579936637912743279195959681260326838911375438499416451381937497029176389751269033340646617429244736307124081869902713084355198989587305182216757405461741253600584862954462240722322646385521598608757133147594683589279421924585238453599297184649163633298147044773945037044366867778435580450686921231921706262158026414815998915298308907409030376605976103634110224007416223557615539541311966570405683697945564692714067066933449652578644406830013012648147142170076840254305085733379980210169523287459976795514260609143206053306286135990512640715912900166460767522203387046293007808475930797886239414371213073910545549995189575389045128228137924187735398965740913328282032961277496773264150334315306596508460824529536663279287901544722117163620851464943573093011928170713674829373430400017880629679706783968139343316482962073196667361562062098751862591001700042344369034954740354405468952371954346765099211514207689640236378912914406036600769548771371802617262455767729617345847259167144739733137423553220175583148945780693275330399520279667298769006607495090881582352370086610677199659202730761860124462008937243279057540889261876988925715233442596698087175384492177794510284981337595226021132375713095571955921888856882739657825082195337947317714784453678862008306239769701018887297290801476217236505016285239632338840861143875719445574661759932006548423466304260481746139920737068570689368678919207155730308864889869280470291922445600851290015939984269304459917711316258522700528086485604483827109819524823494064740226127167115589112453671611421400406709560603958939786064043322884552513771629081622106736279462492914157406225181131682794209133340466489668671840152936758523128482207650541990804602350717451387950097229133638946285633460051798985213737881375883154869443319816461554580250940226721302871656602109303492130327561712685638341311036798464826969485500724683119367652954247605495876189460538575147859090970032009906547580915632253489406092114329888992570822881234361178963733780325545174913173010634405692928760322563596668248919718278044660115414675822143221735659652620219880859639338143331035011541231589812343846133040948)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430743064140122955415141140665201276070496203664208791863296 := by
  have h := step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))) 19436
  rw [show get s30 19436 = 115792089237316195430743064140122955415141140665201276070496203664208791863296 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have bit11 : assign z 60 = true := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (115792089237316195430743064140122955415141140665201276070496203664208791863296 : Nat).testBit i → i=45 ∨ i=52 ∨ i=59 ∨ i=60 ∨ i=121 ∨ i=126 ∨ i=157 ∨ i=183 ∨ i=186 ∨ i=189 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195430743064140122955415141140665201276070496203664208791863296 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195430743064140122955415141140665201276070496203664208791863296 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195430743064140122955415141140665201276070496203664208791863296 : Nat).testBit i.val → i.val=45 ∨ i.val=52 ∨ i.val=59 ∨ i.val=60 ∨ i.val=121 ∨ i.val=126 ∨ i.val=157 ∨ i.val=183 ∨ i.val=186 ∨ i.val=189 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
