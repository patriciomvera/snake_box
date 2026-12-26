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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275109379))) (.fork (.fork (leaf 2348851203) (leaf 1275125763)) (.fork (leaf 2348867587) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))))) (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (.fork (leaf 9866109059) (leaf 10939850883)))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (.fork (leaf 58638879653990817760051331) (leaf 1089541)))))) (.fork (.fork (.fork (.fork (leaf 7147429601283) (leaf 20341569134595)) (.fork (leaf 11545744547843) (leaf 20341837570051))) (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))))) (.fork (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (leaf 108312969388163) (leaf 7231862348606289805445)) (.fork (leaf 1105927) (.fork (leaf 39033266823171) (leaf 39033669476355)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (.fork (leaf 22541666164741) (leaf 40134925950981))))) (.fork (.fork (.fork (leaf 22541666230281) (leaf 40134926082057)) (.fork (leaf 79791760533807327459983364) (.fork (leaf 84122371432581) (leaf 92918464454789)))) (.fork (.fork (leaf 110510650499205) (leaf 92919001325701)) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241)))))) (.fork (.fork (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (.fork (leaf 7379382255801213173892) (leaf 7379454313395251101828)))) (.fork (.fork (leaf 7379454317793297612932) (leaf 7379454317793767399558)) (.fork (leaf 41232558546947) (.fork (leaf 41232692764675) (leaf 41233498071043))))) (.fork (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (.fork (leaf 111610833232003) (leaf 111611906973827)))) (.fork (.fork (leaf 1155085) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 42334217707533) (leaf 24740957888517)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 81000833945388945089052676) (leaf 86321394720901))) (.fork (.fork (leaf 95117487743109) (leaf 112710479126669)) (.fork (leaf 112710479093893) (.fork (leaf 1171471) (leaf 25840603766799))))) (.fork (.fork (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886)) (.fork (leaf 81605370723245044522893318) (.fork (leaf 96217938927759) (leaf 7600770206283894702214)))) (.fork (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)) (.fork (leaf 18143082831885) (.fork (leaf 44532435656717) (leaf 82208726765350394861289480)))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (leaf 97316511015053))) (.fork (.fork (leaf 114908697059465) (leaf 97317584773263)) (.fork (leaf 114908697043081) (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080))))) (.fork (.fork (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)) (.fork (leaf 7674638256168252850312) (.fork (leaf 7674638256168252833928) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 82814444134824463330082835) (.fork (leaf 83023128322179) (leaf 85222151577731)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 116008611373187)) (.fork (leaf 116008879808643) (leaf 7748434236364146507923))) (.fork (.fork (leaf 1220629) (leaf 46730922074131)) (.fork (leaf 15944596496389) (.fork (leaf 46731190542357) (leaf 46730922074117))))) (.fork (.fork (.fork (leaf 83417800140907063963435012) (leaf 86321931657363)) (.fork (leaf 99516071190675) (.fork (leaf 117108257235091) (leaf 99516339626131)))) (.fork (.fork (leaf 117108525670547) (leaf 117110136283283)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317)))))) (.fork (.fork (.fork (.fork (leaf 99516071190661) (leaf 117110136316053)) (.fork (leaf 99516339626117) (.fork (leaf 117108525670533) (leaf 117110136348821)))) (.fork (.fork (leaf 117110136283269) (leaf 7822230218758660702340)) (.fork (leaf 1237015) (.fork (leaf 17044108140563) (leaf 47830836387863))))) (.fork (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301523)) (.fork (leaf 100615582834835) (.fork (leaf 118207768879251) (leaf 100615985504407)))) (.fork (.fork (leaf 118208171548823) (leaf 118209782161559)) (.fork (leaf 100615985488019) (.fork (leaf 118208171532435) (leaf 118209782145171)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 118209782210711) (leaf 7895918115861830975622)) (.fork (leaf 1253401) (leaf 31338296188949))) (.fork (.fork (leaf 48932092911641) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568))))) (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 119307280507017) (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)))) (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (.fork (leaf 7969822190145161560200) (leaf 1269787)))))) (.fork (.fork (.fork (.fork (leaf 32437673631771) (leaf 32437539397651)) (.fork (leaf 50031738724379) (leaf 32437673615379))) (.fork (.fork (leaf 50031738740763) (leaf 50031738707987)) (.fork (leaf 85232590831888008332066826) (.fork (leaf 87421711769747) (leaf 120407194837147))))) (.fork (.fork (.fork (leaf 120407060603027) (leaf 120407194820755)) (.fork (leaf 8043618172539877081226) (.fork (leaf 1286173) (leaf 18143888236557)))) (.fork (.fork (leaf 15944730714125) (leaf 85837127663781805736280076)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 103914654638235) (leaf 86322065875085)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 103914386186389) (leaf 103914386186381)) (.fork (leaf 121508719730843) (leaf 103914654638229))) (.fork (.fork (leaf 103914654638221) (leaf 121508719763613)) (.fork (leaf 103914386137229) (.fork (leaf 121508719730837) (leaf 8117288054694580748428))))) (.fork (.fork (.fork (leaf 1302559) (leaf 52229017165851)) (.fork (leaf 52228882915351) (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 86441664369572064459407374) (leaf 122606352326811)) (.fork (leaf 105014166282391) (.fork (leaf 122608365609119) (leaf 105014032031895)))))) (.fork (.fork (.fork (.fork (leaf 122606218076311) (leaf 122606218076303)) (.fork (leaf 122608365592727) (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)))) (.fork (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)) (.fork (leaf 8191210140627843072142) (.fork (leaf 8191210140077751713934) (leaf 1318945))))) (.fork (.fork (.fork (leaf 35736342749213) (leaf 18144022437905)) (.fork (leaf 35736342749209) (.fork (leaf 53328528793625) (leaf 35736342749201)))) (.fork (.fork (leaf 53330676293663) (leaf 18143888220177)) (.fork (leaf 35736342732825) (.fork (leaf 53330676293661) (leaf 35736342700049)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53328528744465) (leaf 53330676293657)) (.fork (leaf 53330676293649) (leaf 88521357631641))) (.fork (.fork (leaf 88521357631633) (leaf 123705863954589)) (.fork (leaf 88521357598865) (.fork (leaf 123705863954585) (leaf 123705863954577))))) (.fork (.fork (.fork (leaf 88521223381137) (leaf 123705863938201)) (.fork (leaf 123705863938193) (.fork (leaf 123705863905425) (leaf 21442960056323)))) (.fork (.fork (leaf 23641983311875) (leaf 91820295217283)) (.fork (leaf 94019318472835) (.fork (leaf 124805644050563) (leaf 94019452690563)))))) (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 8338730055520019054755) (leaf 1351717))) (.fork (.fork (leaf 24741763391523) (leaf 55528088969251)) (.fork (leaf 55528357404707) (.fork (leaf 24741763391493) (leaf 55528357437477))))) (.fork (.fork (.fork (leaf 55528088969221) (leaf 55528357404677)) (.fork (leaf 88255274414891845003001860) (.fork (leaf 99517145063587) (leaf 125905424130211)))) (.fork (.fork (leaf 125906229436579) (leaf 99517413531813)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125906229436549) (leaf 6641602578041397330052)) (.fork (leaf 8412526040113757855906) (leaf 8412490009117514285188))) (.fork (.fork (leaf 8412526040113556504708) (leaf 8412526040113757855876)) (.fork (leaf 1368103) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462))))) (.fork (.fork (.fork (leaf 96218610196643) (leaf 100616656707747)) (.fork (leaf 100617059377319) (.fork (leaf 127005338443943) (leaf 127005875314855)))) (.fork (.fork (leaf 100617059360931) (leaf 127005338427555)) (.fork (leaf 127005875298467) (.fork (leaf 127005875364007) (leaf 8486285992611741450374)))))) (.fork (.fork (.fork (.fork (leaf 1384489) (leaf 22542605918217)) (.fork (leaf 57728185999399) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)))) (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 97318121824421) (leaf 101716168335525))))) (.fork (.fork (.fork (leaf 92919941079177) (leaf 128104447402149)) (.fork (leaf 128104447402121) (.fork (leaf 97318121808009) (leaf 128104447385737)))) (.fork (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)) (.fork (leaf 8560118005452542083208) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1400875) (leaf 32438747504683)) (.fork (leaf 58827026571307) (leaf 32438613270563))) (.fork (.fork (leaf 58827831877675) (leaf 32438747488291)) (.fork (leaf 58827831861283) (.fork (leaf 129204361732267) (leaf 129204361715875))))) (.fork (.fork (.fork (leaf 8633913991695816810634) (leaf 8633913990596238000266)) (.fork (leaf 1417261) (.fork (leaf 59926672416811) (leaf 24741897609229)))) (.fork (.fork (leaf 59926403964965) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))))) (.fork (.fork (.fork (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)) (.fork (leaf 1433647) (leaf 61026049810471))) (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 97318524510375) (leaf 105015240155307))))) (.fork (.fork (.fork (leaf 131403519221931) (leaf 131403519221927)) (.fork (leaf 131404458762415) (.fork (leaf 105015105904783) (leaf 7010555477762724118670)))) (.fork (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)) (.fork (leaf 8781505959783715651726) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1450033) (leaf 26941189365801)) (.fork (leaf 35737416622125) (leaf 26941189365777))) (.fork (.fork (leaf 62125695688749) (leaf 35737416622121)) (.fork (leaf 26941189333009) (.fork (leaf 35737416622097) (leaf 62126769446959))))) (.fork (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 62125695672361) (.fork (leaf 35737416605713) (leaf 62126769446957)))) (.fork (.fork (leaf 62125695672337) (leaf 35737416572945)) (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 97318524526737)))))) (.fork (.fork (.fork (.fork (leaf 97318524493969) (leaf 132503030849705)) (.fork (leaf 132503030849681) (.fork (leaf 132503030800529) (leaf 7084346957107568115856)))) (.fork (.fork (leaf 8855301943827497320616) (leaf 8855301943827497320592)) (.fork (leaf 8855301943827363070096) (.fork (leaf 1466419) (leaf 63225878470707))))) (.fork (.fork (.fork (leaf 63225878437923) (leaf 63225878437907)) (.fork (leaf 133602945179827) (.fork (leaf 133602810945699) (leaf 133602810945683)))) (.fork (.fork (leaf 133602945163427) (leaf 133602945163411)) (.fork (leaf 101716973625493) (.fork (leaf 103915996881045) (leaf 134702859460773)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9002839869819446395028) (leaf 1499191)) (.fork (leaf 93696104730989123407855638) (leaf 105015777091751))) (.fork (.fork (leaf 101717107859607) (leaf 100617327796375)) (.fork (leaf 135801968320663) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158))))) (.fork (.fork (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)) (.fork (leaf 9076653869361651826838) (.fork (leaf 9076653868811560468630) (leaf 1515577)))) (.fork (.fork (leaf 35737953558569) (leaf 35737953443865)) (.fork (leaf 94300641405253634983526424) (.fork (leaf 101717107974313) (leaf 101717107974297)))))) (.fork (.fork (.fork (.fork (leaf 136901614297269) (leaf 101717107875993)) (.fork (leaf 136901614297257) (leaf 136901614297241))) (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136901614280857) (.fork (leaf 136901614182553) (leaf 9150449853405299277976))))) (.fork (.fork (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770)) (.fork (leaf 94905178124558541550665754) (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562)))) (.fork (.fork (leaf 103915996946589) (leaf 139100905971869)) (.fork (leaf 9298023808194401697964) (.fork (leaf 1564735) (leaf 35738356244527)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 35738356244511) (leaf 69823350956091)) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (.fork (leaf 69823350956063) (leaf 69823216705591)) (.fork (leaf 34638576082975) (.fork (leaf 69823216705583) (leaf 69823216705567))))) (.fork (.fork (.fork (leaf 69823216607263) (leaf 105015642808479)) (.fork (leaf 140200551833775) (.fork (leaf 140200551833759) (leaf 140200551768223)))) (.fork (.fork (leaf 9371810785588751483038) (leaf 96716463925156082222497824)) (.fork (leaf 96718788228421268288241712) (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)))))) (.fork (.fork (.fork (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)) (.fork (leaf 55531042054213) (.fork (leaf 55531042086981) (leaf 55530505150469)))) (.fork (.fork (leaf 55531042021381) (leaf 97926681079912863791333380)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))))) (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 117111747289221)))) (.fork (.fork (leaf 125908377182341) (leaf 8412670172896167502018)) (.fork (leaf 7822338331541218279556) (.fork (leaf 8412634141899923931268) (leaf 8412670170696942895236)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 5839069255) (leaf 6912811079))) (.fork (.fork (leaf 4899528711) (leaf 5839052807)) (.fork (leaf 6912794631) (.fork (leaf 807167736395659413314345648134) (leaf 13893181639))))) (.fork (.fork (.fork (leaf 14430052551) (leaf 15503794375)) (.fork (leaf 13490512007) (.fork (leaf 14430101703) (leaf 15503843527)))) (.fork (.fork (leaf 15503909063) (leaf 14430036103)) (.fork (leaf 15503777927) (.fork (leaf 69521130762156212991049862) (leaf 1646665)))))) (.fork (.fork (.fork (.fork (leaf 44535120453701) (leaf 57729259987013)) (.fork (leaf 48933703852103) (leaf 57729796874311))) (.fork (.fork (leaf 44535120453641) (leaf 57730333745223)) (.fork (leaf 57729259986953) (.fork (leaf 114912455614661) (leaf 119310502125765))))) (.fork (.fork (.fork (leaf 128106595147973) (leaf 110514274869385)) (.fork (leaf 119311039013063) (.fork (leaf 128107132035271) (leaf 114912455614601)))) (.fork (.fork (leaf 128107668906183) (leaf 119310502125705)) (.fork (leaf 128106595147913) (.fork (leaf 8560262142083443753096) (leaf 74)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 202) (leaf 7181393995)) (.fork (leaf 817072465783336024931681452042) (leaf 13893214411))) (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (.fork (leaf 14698537163) (leaf 15772278987))))) (.fork (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (.fork (leaf 70730204155725631133859978) (leaf 1679437)))) (.fork (.fork (leaf 44535388921925) (leaf 51132727140427)) (.fork (leaf 59928820162635) (.fork (leaf 44535388921869) (leaf 42336231399437)))))) (.fork (.fork (.fork (.fork (leaf 59929625469003) (leaf 51132458688525)) (.fork (leaf 114912724082885) (.fork (leaf 121509793849541) (leaf 130305886871749)))) (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 130305886871693) (.fork (leaf 8707854109071898083468) (leaf 1695823))))) (.fork (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 114912858300615)))) (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 113813078204559) (.fork (leaf 1712209) (leaf 62127843418185)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 44535388905489) (leaf 62128917192781)) (.fork (leaf 62127843418129) (leaf 62128917192777))) (.fork (.fork (leaf 53331750363153) (leaf 62127843385361)) (.fork (leaf 62128917192721) (.fork (leaf 101553310987325458780586000) (leaf 123709085556937))))) (.fork (.fork (.fork (leaf 132506252353741) (leaf 123709085556881)) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321)))) (.fork (.fork (leaf 132506252353681) (leaf 8855378520966094717072)) (.fork (leaf 63227757764691) (.fork (leaf 63228026200147) (leaf 63227623530515)))))) (.fork (.fork (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (.fork (leaf 133605361377491) (leaf 133605092909203)))) (.fork (.fork (leaf 133605361344659) (leaf 8043744303020015894674)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))))) (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 119311307415701) (leaf 9003002018649834406084)))) (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1761367) (leaf 52232775721031)) (.fork (leaf 52232641372183) (leaf 103367511432038939215151126))) (.fork (.fork (leaf 119311441748167) (leaf 122610110881991)) (.fork (leaf 135804250415303) (.fork (leaf 119311441649815) (leaf 122609976631495))))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 122609976533143)) (.fork (leaf 135804116066455) (.fork (leaf 9076798002144061571222) (leaf 1777753)))) (.fork (.fork (leaf 53332287348761) (leaf 53332287332425)) (.fork (leaf 53332287332377) (.fork (leaf 48933972287513) (leaf 53332287234073)))))) (.fork (.fork (.fork (.fork (leaf 103972048137830297584074776) (leaf 123709622509781)) (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136904298930391)))) (.fork (.fork (leaf 123709622509721) (leaf 136903762043033)) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337))))) (.fork (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033)))) (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 9150593986187843240136) (.fork (leaf 8265118743802991411352) (leaf 9150593986187843141784)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9150593986187708924056) (leaf 52233044189259)) (.fork (leaf 51133398212635) (leaf 52232909840411))) (.fork (.fork (leaf 104576584825608357357961242) (leaf 122610379350219)) (.fork (leaf 121510733373595) (.fork (leaf 122610245066955) (leaf 138003676356811))))) (.fork (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 9224371956933029675162) (.fork (leaf 1810525) (leaf 53332555817045)))) (.fork (.fork (leaf 68725987057755) (leaf 68725718605909)) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 68725987057741)))))) (.fork (.fork (.fork (.fork (leaf 53332555702301) (leaf 68725987057693)) (.fork (leaf 68725718556749) (leaf 68725718556701))) (.fork (.fork (leaf 105180088500219139439820828) (leaf 105181121517887267174711324)) (.fork (leaf 123709890978005) (.fork (leaf 139103322218715) (leaf 123709890977949))))) (.fork (.fork (.fork (leaf 121510733455517) (leaf 139103053766813)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701)))) (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9298167940976811344076) (leaf 1826911)) (.fork (leaf 69825498701915) (leaf 53332690034719))) (.fork (.fork (leaf 69825498701911) (leaf 53332690001951)) (.fork (leaf 69825498701855) (.fork (leaf 69825364451415) (leaf 69825364451359))))) (.fork (.fork (.fork (leaf 69825364418591) (leaf 105784551419033653416149022)) (.fork (leaf 123710025195735) (.fork (leaf 140202833862875) (leaf 123710025195679)))) (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862815) (.fork (leaf 140202699612319) (leaf 140202699579551)))))) (.fork (.fork (.fork (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766)) (.fork (leaf 9371950412022486253726) (.fork (leaf 1843297) (leaf 53332690051161)))) (.fork (.fork (leaf 53332690051153) (leaf 53332555800657)) (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))))) (.fork (.fork (.fork (leaf 106390194929469984315408416) (leaf 123710025179345)) (.fork (leaf 123710025179297) (.fork (leaf 123710025113761) (leaf 9445746397716005191888)))) (.fork (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840)) (.fork (leaf 9445746397716005126304) (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 63229100073059) (leaf 63228697403427)) (.fork (leaf 133606166798563) (leaf 133606435234019))) (.fork (.fork (leaf 133606032564387) (leaf 133606435250403)) (.fork (leaf 133606166782115) (.fork (leaf 133606435217571) (leaf 8634112179769926238370))))) (.fork (.fork (.fork (leaf 1876069) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852)))) (.fork (.fork (leaf 125909316706469) (leaf 130307766132901)) (.fork (leaf 128108474179749) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)))))) (.fork (.fork (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))) (.fork (.fork (leaf 1892455) (leaf 61029942616135)) (.fork (leaf 57731273252903) (.fork (leaf 61029808136231) (leaf 131407277777095))))) (.fork (.fork (.fork (leaf 128108608413863) (leaf 131407143526599)) (.fork (leaf 127008828350631) (.fork (leaf 135805726941383) (leaf 135805189808295)))) (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 62129454243941) (.fork (leaf 57731273498665) (leaf 62129454243881)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 57731139051561) (leaf 62129453998121))) (.fork (.fork (leaf 132506789404901) (leaf 136904835916005)) (.fork (leaf 128108608659625) (.fork (leaf 136905372803303) (leaf 132506789404841))))) (.fork (.fork (.fork (leaf 136904835915945) (leaf 136905372803301)) (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 136904835899593)))) (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081)))))) (.fork (.fork (.fork (.fork (leaf 136904835670185) (leaf 9150666052579048063176)) (.fork (leaf 9150666052579048063144) (.fork (leaf 8855486620552901755048) (leaf 9150634525732254580904)))) (.fork (.fork (leaf 9150666052578913616040) (leaf 61030211084363)) (.fork (leaf 61030076604459) (.fork (leaf 109412288176133265261609002) (leaf 131407546245323))))) (.fork (.fork (.fork (leaf 138004616011979) (leaf 130307900137643)) (.fork (leaf 131407411765419) (.fork (leaf 129207851638955) (leaf 9224444023324234498218)))) (.fork (.fork (leaf 1941613) (leaf 62129722712109)) (.fork (leaf 59930565189677) (.fork (leaf 68726792478765) (leaf 68727060930661)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 68727060930637) (leaf 68727060930605))) (.fork (.fork (leaf 62129722466349) (leaf 68726792429645)) (.fork (leaf 68726792429613) (.fork (leaf 59930162339885) (leaf 68726792233005))))) (.fork (.fork (.fork (leaf 132507057873125) (leaf 139104396091627)) (.fork (leaf 139104127639781) (.fork (leaf 139104396091621) (leaf 132507057823949)))) (.fork (.fork (leaf 139104396091597) (leaf 139104396091565)) (.fork (leaf 139104127590605) (.fork (leaf 9298240007368016167084) (leaf 9298240007368015970476)))))) (.fork (.fork (.fork (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292)) (.fork (leaf 1957999) (leaf 62129856929895))) (.fork (.fork (leaf 69826572574827) (leaf 62129856929839)) (.fork (leaf 69826572574823) (.fork (leaf 69826572574767) (leaf 69826438324271))))) (.fork (.fork (.fork (leaf 69826438291503) (leaf 110620845065368920025317422)) (.fork (leaf 132507192090855) (.fork (leaf 140203907735787) (leaf 132507192090799)))) (.fork (.fork (leaf 140203907735783) (leaf 132507192058031)) (.fork (leaf 140203907735727) (.fork (leaf 131407411994799) (leaf 140203773485231)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140203773452463) (leaf 9372026984762366017742)) (.fork (leaf 9372026984762365821102) (leaf 9372026984762097385646))) (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 62129856913489) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))))) (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 132507192107217) (.fork (leaf 132507192074449) (leaf 132507057856721)))) (.fork (.fork (leaf 132507057856689) (leaf 132507057660081)) (.fork (leaf 9445818464107210014928) (.fork (leaf 9445818464107210014896) (leaf 8892402629997261095088)))))) (.fork (.fork (.fork (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832)) (.fork (leaf 9445818463007429755056) (.fork (leaf 114) (leaf 242)))) (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679267) (.fork (leaf 7852679251) (leaf 7852679219))))) (.fork (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (.fork (leaf 7986896947) (leaf 8255332451)))) (.fork (.fork (leaf 8255332403) (leaf 7718330451)) (.fork (leaf 7718330419) (.fork (leaf 7718199347) (leaf 16577896691)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (leaf 16443662515))) (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (.fork (leaf 16577880243) (leaf 16846315747))))) (.fork (.fork (.fork (leaf 16846315731) (leaf 16309313747)) (.fork (leaf 16309313715) (.fork (leaf 16309182643) (leaf 75566940623010503428030642)))) (.fork (.fork (leaf 2007157) (leaf 68727329415269)) (.fork (leaf 68727329415253) (.fork (leaf 64329148571733) (leaf 139104933028083)))))) (.fork (.fork (.fork (.fork (leaf 136905641320677) (leaf 136905641320661)) (.fork (leaf 136905641320629) (leaf 139104664576229))) (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 134706483732693) (.fork (leaf 134706483732661) (leaf 134706483601589))))) (.fork (.fork (.fork (leaf 2023543) (leaf 69826975260775)) (.fork (leaf 69826975260759) (.fork (leaf 69826975260727) (leaf 140204444672243)))) (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 136905775538359) (.fork (leaf 140204310421735) (leaf 140204310421719)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140204310421687) (leaf 135805995376823)) (.fork (leaf 135805995245751) (leaf 136905775325369))) (.fork (.fork (leaf 136905641238713) (leaf 136904835801273)) (.fork (leaf 9445854497302812360920) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816))))) (.fork (.fork (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)) (.fork (leaf 9445854496202495295672) (.fork (leaf 2056315) (leaf 69827377979507)))) (.fork (.fork (leaf 68727732068411) (leaf 69827243696235)) (.fork (leaf 69827243696219) (.fork (leaf 69827243696187) (leaf 67627683504187)))))) (.fork (.fork (.fork (.fork (leaf 67627683373115) (leaf 140204713140467)) (.fork (leaf 139105067229419) (.fork (leaf 139105067229403) (leaf 140204578857195)))) (.fork (.fork (leaf 140204578857179) (leaf 9372081034554964132026)) (.fork (leaf 2072701) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772))))) (.fork (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852565098911132447113276) (.fork (leaf 114852675792886373586534460) (leaf 139105067180221)))) (.fork (.fork (leaf 9445872513900345131228) (leaf 2089087)) (.fork (leaf 115457138711704186634747966) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718)) (.fork (leaf 140204578824383) (leaf 9445881521099734106302))) (.fork (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)) (.fork (leaf 9445881518900173848766) (.fork (leaf 9408965512754617893054) (leaf 70927023841393))))) (.fork (.fork (.fork (leaf 70927023841377) (leaf 70927023841345)) (.fork (leaf 70927023743073) (.fork (leaf 70927023743041) (leaf 70927023611969)))) (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 70926889394241) (.fork (leaf 70926084087873) (leaf 3162371)))))) (.fork (.fork (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3219847) (leaf 3227907))) (.fork (.fork (leaf 3252619) (leaf 3260675)) (.fork (leaf 3285391) (.fork (leaf 3293443) (leaf 3326211))))) (.fork (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3482023) (.fork (leaf 3514795) (leaf 3547567)))) (.fork (.fork (leaf 3383707) (leaf 3211529)) (.fork (leaf 3178765) (.fork (leaf 3195149) (leaf 3211535)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3244303) (leaf 3293455)) (.fork (leaf 3326223) (leaf 3457297))) (.fork (.fork (leaf 3490065) (leaf 3358995)) (.fork (leaf 3195157) (.fork (leaf 3227927) (leaf 3408153))))) (.fork (.fork (.fork (leaf 3424537) (leaf 3490073)) (.fork (leaf 3277083) (.fork (leaf 3326235) (leaf 3391773)))) (.fork (.fork (leaf 3359007) (leaf 3522847)) (.fork (leaf 3178789) (.fork (leaf 3211559) (leaf 3227943)))))) (.fork (.fork (.fork (.fork (leaf 3309863) (leaf 3326247)) (.fork (leaf 3408169) (.fork (leaf 3424553) (leaf 3457321)))) (.fork (.fork (leaf 3506473) (leaf 3522857)) (.fork (leaf 3375405) (.fork (leaf 3391789) (leaf 3440941))))) (.fork (.fork (.fork (leaf 3457325) (leaf 3522861)) (.fork (leaf 3359023) (.fork (leaf 3408175) (leaf 3457327)))) (.fork (.fork (leaf 3522863) (leaf 3359031)) (.fork (leaf 3424567) (.fork (leaf 3309881) (leaf 3359035)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3391803) (leaf 3440955)) (.fork (leaf 3473723) (leaf 3522875))) (.fork (.fork (leaf 3350935) (leaf 3375425)) (.fork (leaf 3408193) (.fork (leaf 3440961) (leaf 3473729))))) (.fork (.fork (.fork (leaf 3506497) (leaf 3522881)) (.fork (leaf 3547567) (.fork (leaf 3195205) (leaf 3162439)))) (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3260743) (.fork (leaf 3342663) (leaf 3162443)))))) (.fork (.fork (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3260747) (leaf 3342667))) (.fork (.fork (leaf 3178833) (leaf 3211601)) (.fork (leaf 3244369) (.fork (leaf 3424597) (leaf 3539287))))) (.fork (.fork (.fork (leaf 3277145) (leaf 3359067)) (.fork (leaf 3178845) (.fork (leaf 3244383) (leaf 3277151)))) (.fork (.fork (leaf 3318163) (leaf 3342687)) (.fork (leaf 3408225) (.fork (leaf 3490145) (leaf 3514795)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3375461) (leaf 3391845)) (.fork (leaf 3424613) (leaf 3539301))) (.fork (.fork (leaf 3359083) (leaf 3391851)) (.fork (leaf 3457387) (.fork (leaf 3539307) (leaf 3211631))))) (.fork (.fork (.fork (leaf 3244399) (leaf 3285391)) (.fork (leaf 3342703) (.fork (leaf 3375473) (leaf 3408241)))) (.fork (.fork (leaf 3441009) (leaf 3457393)) (.fork (leaf 3482023) (.fork (leaf 3539313) (leaf 3252619)))))) (.fork (.fork (.fork (.fork (leaf 3449251) (leaf 3187075)) (.fork (leaf 3219847) (.fork (leaf 3375485) (leaf 3391869)))) (.fork (.fork (leaf 3416479) (leaf 3441021)) (.fork (leaf 3473789) (.fork (leaf 3506557) (leaf 3539325))))) (.fork (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (.fork (leaf 3473791) (leaf 3539327)))) (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 1138695) (.fork (leaf 1105931) (leaf 9663807495)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9664782352) (leaf 10200743943)) (.fork (leaf 10201653272) (leaf 10603446279))) (.fork (.fork (leaf 10604306462) (leaf 11274616839)) (.fork (leaf 11275395112) (.fork (leaf 11677319175) (leaf 11678048302))))) (.fork (.fork (.fork (leaf 12080021511) (leaf 12080701492)) (.fork (leaf 12885426183) (.fork (leaf 12886007872) (leaf 1105999)))) (.fork (.fork (leaf 1695879) (leaf 14227767303)) (.fork (leaf 14228185172) (.fork (leaf 15033171975) (leaf 15033491552)))))) (.fork (.fork (.fork (.fork (leaf 15301640199) (leaf 15301927012)) (.fork (leaf 16107044871) (leaf 16107233392))) (.fork (.fork (leaf 16643981319) (leaf 16644104312)) (.fork (leaf 16912449543) (.fork (leaf 16912539772) (leaf 9663807499))))) (.fork (.fork (.fork (leaf 9664815120) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 10603446283) (leaf 10604339230)))) (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12080734260) (leaf 12885426187)) (.fork (leaf 12886040640) (leaf 1695883))) (.fork (.fork (leaf 14228217940) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 15301640203) (leaf 15301959780))))) (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 16912449547)))) (.fork (.fork (leaf 16912572540) (leaf 83572547584016)) (.fork (leaf 86871082516496) (.fork (leaf 92368640737296) (leaf 95667175669776)))))) (.fork (.fork (.fork (.fork (leaf 98965710602256) (leaf 105562780467216)) (.fork (leaf 9664323600) (.fork (leaf 13892714512) (leaf 123154966773776)))) (.fork (.fork (leaf 131951059927056) (leaf 136349106503696)) (.fork (leaf 138548129792016) (.fork (leaf 86871619387416) (leaf 92369177608216))))) (.fork (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 105563317338136) (.fork (leaf 10201194520) (leaf 13892780056)))) (.fork (.fork (leaf 116558433779736) (leaf 123155503644696)) (.fork (leaf 125354526933016) (.fork (leaf 131951596797976) (leaf 136349643374616)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 138548666662936) (leaf 92369580261406)) (.fork (leaf 95668115193886) (leaf 98966650126366))) (.fork (.fork (leaf 105563719991326) (leaf 10603847710)) (.fork (leaf 13892829214) (.fork (leaf 116558836432926) (leaf 123155906297886))))) (.fork (.fork (.fork (leaf 125354929586206) (leaf 131951999451166)) (.fork (leaf 136350046027806) (.fork (leaf 138549069316126) (leaf 95668786282536)))) (.fork (.fork (leaf 98967321215016) (leaf 105564391079976)) (.fork (leaf 11274936360) (.fork (leaf 13892911144) (leaf 116559507521576)))))) (.fork (.fork (.fork (.fork (leaf 123156577386536) (leaf 125355600674856)) (.fork (leaf 131952670539816) (.fork (leaf 136350717116456) (leaf 138549740404776)))) (.fork (.fork (leaf 98967723868206) (leaf 105564793733166)) (.fork (leaf 11677589550) (.fork (leaf 13892960302) (leaf 116559910174766))))) (.fork (.fork (.fork (leaf 123156980039726) (leaf 125356003328046)) (.fork (leaf 131953073193006) (.fork (leaf 136351119769646) (leaf 138550143057966)))) (.fork (.fork (leaf 105565196386356) (leaf 12080242740)) (.fork (leaf 13893009460) (.fork (leaf 116560312827956) (leaf 123157382692916)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125356405981236) (leaf 131953475846196)) (.fork (leaf 136351522422836) (leaf 138550545711156))) (.fork (.fork (leaf 12885549120) (leaf 13893107776)) (.fork (leaf 116561118134336) (.fork (leaf 123158187999296) (leaf 125357211287616))))) (.fork (.fork (.fork (leaf 131954281152576) (leaf 136352327729216)) (.fork (leaf 138551351017536) (.fork (leaf 14227767375) (leaf 14228774996)))) (.fork (.fork (leaf 15033172047) (leaf 15034081376)) (.fork (leaf 15301640271) (.fork (leaf 15302516836) (leaf 16107044943)))))) (.fork (.fork (.fork (.fork (leaf 16107823216) (leaf 16643981391)) (.fork (leaf 16644694136) (.fork (leaf 16912449615) (leaf 16913129596)))) (.fork (.fork (leaf 123159530176596) (leaf 125358553464916)) (.fork (leaf 131955623329876) (.fork (leaf 136353669906516) (leaf 138552693194836))))) (.fork (.fork (.fork (leaf 125359358771296) (leaf 131956428636256)) (.fork (leaf 136354475212896) (.fork (leaf 138553498501216) (leaf 131956697071716)))) (.fork (.fork (leaf 136354743648356) (leaf 138553766936676)) (.fork (leaf 136355548954736) (.fork (leaf 138554572243056) (leaf 138555109113976)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [1, 16] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩,⟨(m.upC 0 0 [2, 16] (by decide)),⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 5] (by decide)),⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩,⟨(m.sepC 2 (by decide)),⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [1, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩,⟨(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)),⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 35] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 35] (by decide)),⟨(m.upC 3 1 [1, 19, 35] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [11, 19, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩⟩,⟨⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 21] (by decide))⟩,⟨(m.upC 5 0 [7, 13, 21] (by decide)),⟨(m.upC 5 0 [7, 21, 37] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 5 0 [1, 21, 37] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩,⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),(m.upC 5 1 [7, 1, 13] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 13, 37] (by decide))⟩,⟨(m.upC 5 1 [1, 13, 37] (by decide)),⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.upC 7 0 [6, 5, 15] (by decide)),⟨(m.upC 7 0 [5, 15, 39] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [6, 5, 23] (by decide))⟩⟩,⟨⟨(m.upC 7 1 [6, 3, 39] (by decide)),(m.upC 7 1 [6, 15, 23] (by decide))⟩,⟨(m.upC 7 1 [5, 3, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩⟩⟩,⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩,⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 1] (by decide)),⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 1, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)),(m.upC 9 1 [8, 11, 13] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 25] (by decide)),⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 1] (by decide)),⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [13, 1, 25] (by decide)),⟨(m.upC 9 1 [13, 1, 41] (by decide)),(m.upC 9 1 [13, 25, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 26] (by decide)),⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),⟨(m.upC 10 1 [8, 14, 42] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.sepC 11 (by decide)),(m.upC 11 0 [9, 15, 27] (by decide))⟩⟩,⟨⟨(m.upC 11 0 [15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 3, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.upC 12 0 [8, 28, 44] (by decide))⟩,⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [13, 8, 44] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩,⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),⟨(m.sepC 13 (by decide)),(m.upC 13 0 [12, 15, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 13 0 [12, 9, 5] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),⟨(m.upC 13 1 [12, 15, 29] (by decide)),(m.upC 13 1 [12, 9, 5] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 13 1 [12, 9, 29] (by decide)),(m.upC 13 1 [12, 5, 29] (by decide))⟩,⟨(m.upC 13 1 [12, 29, 45] (by decide)),(m.upC 13 1 [15, 9, 29] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [15, 5, 29] (by decide)),(m.upC 13 1 [15, 29, 45] (by decide))⟩,⟨(m.upC 13 1 [9, 5, 29] (by decide)),⟨(m.upC 13 1 [9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 46] (by decide))⟩,⟨(m.upC 14 0 [12, 10, 46] (by decide)),⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 0 [12, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 10, 30] (by decide)),⟨(m.upC 14 1 [15, 30, 46] (by decide)),(m.upC 14 1 [12, 10, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩,⟨(m.upC 14 1 [10, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 31] (by decide)),⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 31] (by decide)),⟨(m.upC 15 0 [13, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 13, 11] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 13, 7] (by decide)),(m.upC 15 1 [14, 13, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 7] (by decide)),⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [13, 11, 7] (by decide)),(m.upC 15 1 [13, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [13, 7, 47] (by decide)),⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),⟨(m.upC 16 1 [17, 0, 48] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 16 1 [18, 0, 48] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 19, 21] (by decide)),(m.upC 17 0 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 0 [16, 21, 49] (by decide)),⟨(m.upC 17 0 [19, 21, 1] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [19, 1, 49] (by decide)),(m.upC 17 0 [21, 1, 49] (by decide))⟩,⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)),⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 1] (by decide)),⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 26] (by decide)),⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 22, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 26, 50] (by decide)),⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 19 (by decide)),(m.upC 19 0 [18, 17, 3] (by decide))⟩,⟨(m.upC 19 0 [18, 27, 51] (by decide)),⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),⟨(m.upC 19 1 [18, 17, 23] (by decide)),(m.upC 19 1 [18, 17, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [18, 17, 3] (by decide)),(m.upC 19 1 [18, 17, 51] (by decide))⟩,⟨(m.upC 19 1 [18, 3, 51] (by decide)),⟨(m.upC 19 1 [17, 23, 3] (by decide)),(m.upC 19 1 [17, 3, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [16, 28, 52] (by decide)),⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩,⟨(m.sepC 21 (by decide)),⟨(m.upC 21 0 [20, 23, 53] (by decide)),(m.upC 21 0 [20, 17, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 0 [20, 17, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 20, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.upC 22 1 [23, 18, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 30, 54] (by decide)),⟨(m.upC 22 1 [20, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 21, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 19, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 7] (by decide)),⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [21, 19, 31] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 55] (by decide)),⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 0 [21, 31, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 0 [19, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [19, 31, 55] (by decide)),⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 7, 55] (by decide)),⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))⟩⟩⟩,⟨⟨(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide)),(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))⟩,⟨(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide)),⟨(m.sepC 24 (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 26, 56] (by decide)),⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩,⟨(m.upC 25 1 [27, 17, 9] (by decide)),⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.upC 25 1 [29, 17, 57] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.upC 26 1 [27, 30, 18] (by decide))⟩⟩,⟨⟨(m.upC 26 1 [27, 18, 10] (by decide)),(m.upC 26 1 [24, 18, 10] (by decide))⟩,⟨(m.upC 26 1 [18, 10, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩⟩,⟨⟨(m.upC 27 0 [26, 31, 19] (by decide)),(m.upC 27 0 [31, 19, 11] (by decide))⟩,⟨(m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)),⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 11, 59] (by decide)),⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 1 [25, 21, 13] (by decide)),(m.upC 29 1 [25, 13, 61] (by decide))⟩,⟨(m.lowC 29 1 [28, 31, 25, 21, 61] (by decide)),⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 26, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 14] (by decide)),⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 62] (by decide)),⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩⟩,⟨⟨(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩,⟨(m.upC 33 0 [35, 41, 49] (by decide)),⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [37, 49, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 41] (by decide)),⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 37, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 49, 1] (by decide)),⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [35, 42] (by decide)),(m.upC 34 0 [35, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩,⟨(m.upC 34 0 [50, 2] (by decide)),⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩,⟨(m.upC 34 1 [35, 2] (by decide)),⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 39, 3] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 51, 3] (by decide)),⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 43] (by decide)),⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [44, 52] (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),⟨(m.upC 36 1 [38, 44] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 53] (by decide)),⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 33] (by decide)),⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 53, 5] (by decide)),⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.sepC 38 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 6] (by decide)),⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 35, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 39 0 [37, 35, 7] (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [37, 55, 7] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [35, 47, 7] (by decide)),(m.upC 39 0 [35, 55, 7] (by decide))⟩,⟨(m.upC 39 0 [47, 55, 7] (by decide)),⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 55] (by decide)),⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),⟨(m.upC 41 1 [43, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 58] (by decide)),⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [34, 58, 10] (by decide)),⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),⟨(m.upC 43 0 [41, 35, 11] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 43 0 [42, 47, 35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 35] (by decide)),⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩⟩,⟨⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 37] (by decide)),⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩,⟨⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 41] (by decide)),⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 47, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 61] (by decide)),⟨(m.upC 45 1 [47, 41, 13] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 13] (by decide)),⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 44, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),⟨(m.upC 46 0 [44, 42, 62] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 42] (by decide)),⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 62, 14] (by decide)),⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 47 0 [46, 45, 39] (by decide)),(m.upC 47 0 [45, 43, 39] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 43, 39] (by decide))⟩,⟨(m.upC 47 1 [46, 43, 15] (by decide)),⟨(m.upC 47 1 [46, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [50, 56, 16] (by decide)),⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 49 1 [48, 33, 17] (by decide)),(m.upC 49 1 [51, 53, 17] (by decide))⟩,⟨(m.upC 49 1 [51, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [51, 34, 18] (by decide)),⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [48, 34, 18] (by decide)),⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩⟩⟩,⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 55] (by decide)),⟨(m.upC 51 0 [50, 49, 19] (by decide)),(m.upC 51 0 [50, 55, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 35, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 19] (by decide)),⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 59, 35] (by decide)),⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩⟩⟩,⟨⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 0 [54, 36, 20] (by decide)),⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩,⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 21] (by decide)),⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 21] (by decide)),⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 61] (by decide)),⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 50] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 50] (by decide)),⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 62, 22] (by decide)),⟨(m.upC 54 1 [52, 50, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))⟩⟩,⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩,⟨(m.upC 55 0 [54, 51, 39] (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 39] (by decide)),⟨(m.upC 55 1 [54, 51, 39] (by decide)),(m.upC 55 1 [53, 51, 39] (by decide))⟩⟩⟩,⟨⟨(m.upC 55 1 [53, 51, 23] (by decide)),(m.upC 55 1 [53, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 48] (by decide)),⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩,⟨(m.upC 56 0 [48, 24] (by decide)),⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩,⟨⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 26] (by decide)),⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.upC 59 1 [58, 43, 27] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [57, 51, 27] (by decide)),(m.upC 59 1 [51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 44] (by decide)),⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 52] (by decide)),⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))⟩,⟨(m.sepC 61 (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [60, 53, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 62 1 [60, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 47] (by decide)),⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [61, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 47, 31] (by decide)),⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩,⟨(m.conC 3 (by decide)),⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 9 (by decide)),⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 3 1 (by decide))⟩,⟨(m.bitC 5 0 (by decide)),⟨(m.bitC 5 1 (by decide)),(m.bitC 6 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 6 2 (by decide)),(m.bitC 6 4 (by decide))⟩,⟨(m.bitC 6 5 (by decide)),(m.bitC 7 3 (by decide))⟩⟩,⟨⟨(m.bitC 7 4 (by decide)),(m.bitC 8 0 (by decide))⟩,⟨(m.bitC 9 1 (by decide)),⟨(m.bitC 10 2 (by decide)),(m.bitC 11 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 12 3 (by decide)),⟨(m.bitC 12 5 (by decide)),(m.bitC 13 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 14 0 (by decide)),(m.bitC 14 5 (by decide))⟩,⟨(m.bitC 17 0 (by decide)),⟨(m.bitC 18 1 (by decide)),(m.bitC 18 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 18 4 (by decide)),(m.bitC 18 5 (by decide))⟩,⟨(m.bitC 19 1 (by decide)),⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 19 4 (by decide)),(m.bitC 19 5 (by decide))⟩,⟨(m.bitC 21 0 (by decide)),⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 21 3 (by decide)),(m.bitC 21 5 (by decide))⟩,⟨(m.bitC 22 0 (by decide)),⟨(m.bitC 22 1 (by decide)),(m.bitC 22 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 22 5 (by decide)),(m.bitC 26 0 (by decide))⟩,⟨(m.bitC 26 2 (by decide)),⟨(m.bitC 27 4 (by decide)),(m.bitC 28 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩,⟨(m.bitC 28 3 (by decide)),(m.bitC 28 5 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩,⟨(m.bitC 31 1 (by decide)),⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩,⟨(m.conC 11 (by decide)),⟨(m.bitC 33 1 (by decide)),(m.bitC 34 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 3 (by decide)),⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 3 (by decide)),(m.bitC 36 5 (by decide))⟩⟩,⟨⟨(m.bitC 39 0 (by decide)),(m.bitC 39 1 (by decide))⟩,⟨(m.bitC 39 2 (by decide)),⟨(m.bitC 41 2 (by decide)),(m.bitC 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 43 3 (by decide)),(m.bitC 44 0 (by decide))⟩,⟨(m.bitC 45 0 (by decide)),⟨(m.bitC 46 2 (by decide)),(m.bitC 46 3 (by decide))⟩⟩⟩,⟨⟨(m.conC 4 (by decide)),(m.bitC 46 5 (by decide))⟩,⟨(m.bitC 47 1 (by decide)),⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 49 0 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),(m.bitC 49 5 (by decide))⟩⟩,⟨⟨(m.bitC 52 0 (by decide)),(m.bitC 52 1 (by decide))⟩,⟨(m.bitC 52 3 (by decide)),⟨(m.bitC 52 5 (by decide)),(m.bitC 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 54 2 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 54 5 (by decide)),⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩,⟨(m.conC 9 (by decide)),⟨(m.bitC 55 5 (by decide)),(m.conC 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 8 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩,⟨(m.bitC 61 3 (by decide)),⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),⟨(m.bitC 62 3 (by decide)),(m.bitC 62 5 (by decide))⟩⟩⟩,⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 0 4 1 (by decide)),⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 19 0 (by decide))⟩,⟨(m.pairC 2 1 19 0 (by decide)),⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 25 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩,⟨(m.pairC 2 0 31 0 (by decide)),⟨(m.pairC 2 1 31 0 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩,⟨(m.pairC 2 1 41 0 (by decide)),⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩,⟨(m.pairC 2 0 61 0 (by decide)),⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩,⟨(m.pairC 4 1 11 0 (by decide)),⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 19 0 (by decide)),(m.pairC 4 1 19 0 (by decide))⟩,⟨(m.pairC 4 0 22 0 (by decide)),⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 25 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 0 31 0 (by decide))⟩,⟨(m.pairC 4 1 31 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩,⟨(m.pairC 4 1 47 0 (by decide)),⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩,⟨(m.pairC 4 0 59 0 (by decide)),⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩,⟨(m.pairC 7 0 14 0 (by decide)),⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 25 0 (by decide)),(m.pairC 7 0 31 0 (by decide))⟩,⟨(m.pairC 7 0 38 0 (by decide)),⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩,⟨(m.pairC 7 0 61 0 (by decide)),⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩,⟨(m.pairC 11 0 31 0 (by decide)),⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩,⟨(m.pairC 11 0 49 0 (by decide)),⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 14 0 19 0 (by decide))⟩,⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 31 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩,⟨(m.pairC 14 0 38 1 (by decide)),⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩,⟨(m.pairC 14 0 59 0 (by decide)),⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 25 0 (by decide)),(m.pairC 19 0 31 0 (by decide))⟩,⟨(m.pairC 19 0 38 0 (by decide)),⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 19 0 47 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩,⟨(m.pairC 19 0 55 0 (by decide)),⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 25 0 (by decide)),(m.pairC 22 0 31 0 (by decide))⟩,⟨(m.pairC 22 0 38 0 (by decide)),⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩,⟨(m.pairC 22 0 55 0 (by decide)),⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 25 0 31 0 (by decide)),(m.pairC 25 0 38 0 (by decide))⟩,⟨(m.pairC 25 0 38 1 (by decide)),⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 55 0 (by decide))⟩,⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 38 0 (by decide)),(m.pairC 31 0 38 1 (by decide))⟩,⟨(m.pairC 31 0 41 0 (by decide)),⟨(m.pairC 31 0 47 0 (by decide)),(m.pairC 31 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 55 0 (by decide)),(m.pairC 31 0 59 0 (by decide))⟩,⟨(m.pairC 31 0 61 0 (by decide)),⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩,⟨(m.pairC 38 0 49 0 (by decide)),⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩,⟨(m.pairC 38 1 59 0 (by decide)),⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩,⟨(m.pairC 41 0 55 0 (by decide)),⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩,⟨(m.pairC 47 0 59 0 (by decide)),⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 55 0 59 0 (by decide)),⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100441601,9395408898,5100507139,9395474436,36243148805,37316890630,39464374279,43759341576,39464439817,43759407114,39464570891,43759538188,43759800333,28589718409231,81366276542480,46182978195473,81367350284306,151736094461971,81369497767956,310099059052565,327691245096982,362875617185815,433244361363480,327692318838809,362876690927642,362878838411291,433247582588956,433251877556253,59379265671200,59379802542113,332092513292322,340888606314531,340889143185444,464034445496357,464035519238182,85771840229415,94567933251624,367281180872745,376077273894954,499222576205867,376077810765868,499223113076781,499224186818606,23356280879,27651248176,19596021809,23354118194,27649085491,55572729909,57720213558,62015180855,53959954488,57720410169,62015377466,62015639611,57718050876,62013018173,178140481753151,230917039886400,195734815412289,230919187501122,178140479787075,230921334984772,230917037920325,459649822396486,477242008440903,512426380529736,442056560644169,477244156055626,512428528144459,459649820430412,512430675628109,477242006474830,512426378563663,28725579856,398961164933269543421546578,55572861011,58794086484,63089053781,55033827414,58794152023,63089119320,63089512537,63086891098,34536232497912903700572,178141555495005,204530908565598,239715280654431,178141553660000,169343313154145,239718501879906,204529832726627,459650896138340,486039175204965,521223547293798,450852653797479,521227842523240,521223545458793,21745864811,25503961197,29798928495,21206896753,56109797491,59867893877,64162861175,55570829433,32174977212080062009466,208931102888059,208930563919996,477245766996093,490440443531390,543217001664639,477245765030016,490439906529409,472846644777090,490439904563331,543216462696580,208932176760965,204533591281798,208931637792903,490441517404296,486042931925129,490440980271242,552014705430667,490440978436236,481642737930381,34536448719079703908494,244119770468495,230925091967120,244119231500433,525629111111826,512434432610451,525628574109844,508035312357525,543222907768982,543220758188183,244120844341400,244120305373337,525630184984730,552018464051355,521231599505564,525629646016669,516831405510814,31947657375,33021399200,31410196641,31409672354,31408623779,33021464740,31947067557,31946543270,31945494695,33020809384,33019236521,26576785579,22281818284,66311590061,67385331886,65774129327,65773605040,65772556465,67385397426,66311000243,66310475956,66309427381,67384742070,67384217783,60941766840,60940718265,56645750970,302267762492004626020765883,274909317206204,274909316681917,257312835670206,556419732115647,547622564827328,547622564303041,547622563254466,556418657849539,556418657325252,556418656276677,538822176313542,538822175264967,538817880297672,279307900653769,279307900129482,560817778692300,547623101763789,547623101239502,547623100190927,560817240772817,560817239724242,543220758712531,543216463745236,279309511921877,274910926442710,279308974526679,279308974002392,279308972953817,270508584964314,270504289997019,560818852565212,556420268658909,556420268134622,560818315170015,560818314645728,218839483159155665702949091,379611858025047785011482853,35421892403824187412712,2416744297419774144179768430825,295012731564574974149791979,25962752021863400147132925538177260,275658258667057333818495214,311907879299243541086212336,23909610725211147210993,2416152819,4026765557,6174249206,10469216503,36780085497,38390698235,40538181885,44833149183,3490025729,4026896643,7248122117,11543089415,37853958409,38390829323,41612054797,45907022095,129757137703184,129756063437073,129756062912786,402469848453395,398071264547092,398071264022805,402469311058198,402469310533911,391706724319651455163306264,33650680691584670011673,31289353326164871090458,33650536567599693697307,33650680682787769553180,394124871286943072905269533,33945864629959086248222,191337842970911,200133935993120,186939257491745,472847183614242,481643276636451,468448598135076,481643813507365,472846644646182,481642737668391,235322603573544,222127925072169,508035851194666,516831944216875,503637265715500,516832481087789,508035312226606,516831405248815,25962752060549764262585005237047601,2357267556681259372349974155570,110874169651,86178107700,26714110299565811962166,2476177510334501902959958921528,37635807919851809476924,379619974628471217820340542,379620269776376397173166400,93181881081063554290827707446968378520659747344707,257527913381994995692802373,2079954478262363281442927644998,276870726549865660946780488,111947911498,110876397900,20203726429766389912307142815322450,295012141304800008190693715,114094936404,4209126706414113260082641113429,29856974723800339790458176694391126,3783414369405650210799482769751,461828554846805744978694489,461828554846755158853521755,473913975381508598435877212,2476177510334555939557612818781,494455678061052546466845023,23041778044314926414897535674814817,158197117715687752731464747466059223396,2060145022143449308805405741413,2476152119350389026202514690406,2139382855178826834701491671399,2436553755900015486631912182120,102822875497,116243075437,301056917940763964056211823,5709682305685905030576451060872606052309700976,291385511383846930658562418,36750364204313750999412,20771653705709708026163038458679669,461828554846805749273661815,295010370147117758516138361,278084965896596592349352315,2228553225847193157073919119741,33650536567599694778750,102284235136,110874038657,2436495720376259463441191375234,309521760167592166357209475,28042366043830084112773,229723062631056051436032390,30550979072081988686219,102284431756,3773395991840173693419877044621,696981374102783336584288512231770890441102,113021522319,110337495440,3119763651097492908273139454353,696979375635865440794415236090395668844946,478750269027835068952154515,484784271504135513069195669,1176138162766888997800771006289238808531353,102285480347,3819501137640591773,267200943162201960253231519,305886569966464981196738976,295004909280271238586569123,2525627403204806843238224007589,2198811231504886504404969623974,113022505383,2535609513438380717716632736168,37783417958417406103978,309521760131528172886528427,2535602258997640921872994177452,2466236504464184582819367489974,470287788290532664729211320,105505984953,20771653705709708188292620749050300,1938474340153056681989179226570437772317118,8600633083084023788327799076557248,470277161668759962972721601,67797605706495997883648211980384342469,309522645683378482124132806,301055294375075096216506825,3119739471842978618173023195596,664302963572076130396118206641637491347917,3070244840157428127491185906126,2535602259293131225968621687248,2139382857244862184151906390481,102283776466,680645826161727554313344698854611398824404,30992789678531565876365894257316309,2416744297419774144189433156054,309522645683402684265075159,20771653687573164220604610439746009,24015492190628864552925920927945178,696981374102704108421036125896660724355548,27009186215327559356893,105505788382,309521760077484981921518048,170161387157184808187556202357419348454,28883300220580992939598538756723175,301056475002715806500065769,20771653702081897369456455469699568,25475914766627096899847914416869873,37783526058004213338611,102286004725,2416740668280843793302265926134,111950074359,490058454424423880722961258604829010432504,1355837163944578456514677199955956259295738,3783299521305122734857978089979,2535592586410618522293267632636,309522645737421677652578813,2535602259293131203978389131774,3525801946881099906468214346239]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 57355645212266531874803151375536769290113821408335200326212432437329413363230104440717380178172449148485566828926256698505236700379670874115894414400980361760165308277808074188005211423632682553319854146146698921190759054011110508007571093561612059088020448849313616863694949865003716958031385950197435838661262264557180954841508704467923945694517885164745347720332271772792525472602050107329881255746720831572394680367099620144323638637596859024248917952531496083774481939224797121593136614302954375629399078254862397329429974374153377123302045337723578670793861287511584176035106877957666485799988486723280243570886192708105853642208496111712805580342644175304225162300584775190282290908475454965038894725977416603898945606559007216044281077400684863419539135466329805032642035378135092247369127445839069708259383003627673808385833913097425869136017694817980625684440913410025206444786925356567533996250486240582916577186753214656462723989099272446505193723314191997840817602064475694970935929005489667954092015119507534595932321609461979706618001595710434339223101908073404613869870666911549421438641657677180976038727674380513270159043333443114226439241339786571517055989318088711019192413527248330506797283508749982457396106403767787651971554991766289116621711914891041535348216420969278114882041321595005812249805800107903793929835225116117852525489213122062079739679582541614281842380278305688890806512560036457548164786953156760179423628482237087207278134735323334730844555203541945894627341055168447685739365445580304354048312365036456369779842614478168708751403925666942138311895432526200156870369127358704665178047830692263172146008274072076930410795061030767192378619179290328427667667772555301132980464352403291458462342690186767909070637658581043755480851411083143711143607274445758042693103203406935305886973256284242503702701221840374200289788358124366434469217563062022014509885383127875903262256475181930186868813290551073865506156139922714437334502699587858292471282197115376819113327737950797987186763516796353407587100530624820699497167627730409950046393945334464740680005554195182909183448188848495275316299187559273901713816507479965136907798335652389259713982262267970219699849997423443820488554453577815016769832466022763569571009942304671172540080778024912314543730107974136551960883574492692236728911344983618174902788555222179487126485488005896613488259260599860069513264263989026245329699061266499053652600858553531502732515820755454509884870517581981026179007312249233212275455817346263617517572459164135133407807176517122986140579692383229531623364679179706521757524661491651334360344211253359721973307615459008065759580786876346844765778802520273287344978978917054297399527604474921881798060164370604344983194600097884094360727315627338466160741381041724845279406333120860485100016913424607547177559507885351362745242562110845401116751292854823793796216807747042207175992707172299728494355948806334194962087775283127932669327153711999618396424136740053232108702008310048098487108933759031634568527135382565719639120613769058013965423806051792182085248949839809742542279477463330053897380884450119507979691410622188135482427897347771807562011345383481921608097991622750607674285282232991310108404657561136751152355290584786736621225679649695757711808500812785636430587904626036333944491376016150035256801201470143089879490277443172411332494821825367400287550123605523573426738957988019870880355863539218760094482602893424538743681267160691182949280813037842170024400044933843438010252918532420214944051256993578665934422086804704919156555538369527284460990076756617888207102369328716253504830419144514022399853105862513596826417386964957728332272430494019100235553208968386629946318974269773156531785096094546401426818308903668611307760088295134765897566382434227785027460076745342373657023601093376994672339987334158740983462549925642657867177004398133397213394663697782515633053829452198669284833198138195815194628540756791859900192331237764937880187360686407198628387061611740626372127126481249867701430822640608895232009983352587084006513853655631113453962041321565503864213749551506745538575917122347138778629267075845989533472639828412928741632666168377727835537792733665931716320131930356807748717882744796827855410985102252383050782721925478515204998260988862033609284270278226104212029076513287941565988334030502604302675083266)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [114095002112,116242289153,2357267556681259363553881133570,1881880445346907620353327534595,309522645665377284733538821,2079960525695456527984223687174,2466273990020489111932176699913,2466266734841771506305476989451,165507466301828424719526007485348647436,1733320387077744279796490441230,34536232493505190302224,297430878405763610013012497,2466237713242430244858865783314,25962752021863400147132925269676563,2436495720376259463441191571988,2466273982050450724810612576789,37634654943360616010264,114094805529,309521760131528172617110043,295011697718145550341771804,696981374102783336584288512231770889916958,37192671561568915329568,301056916553430933890142754,302266581756288516842918435,37192960000856571286054,37192671561572673425960,309522645611314291016176169,304685908918637764114682411,33650104160455031427629,2476152119350389026202514788910,36602664210315653419568,24339961177118580614636569025352241,29856974740725743986936144111047219,696982703330798953933988280747377105998392,30830530399284500837764638853993017,3109780340941191454815375233594,301058836456188620449813052,3773395991840173693417729036864,70456386216624323759461067773664432708,309521760131547963826410058,111946928715,2535602259293131199580342620748,115170382413,2436495720376259463445487063630,461828554846790351815905872,287752387290192786956325457,30992789678531565876414272769593938,30830520495764186554687255288386132,116242420309,3773371812585659403319759999575,479948568225676996370371161,301058541254246842370396764,297423793991242607867564638,20203666990507369752329023168352871,479958604479581744309408361,70457359891139638563532955323616924268,110873776749,115168023150,696982703006230821012279327862065770959471,25475914766627096899847914417197686,308312981777792938081489527,4248764971648702732978275488376,22716853402797709424417319644861050,114097164923,37635771961429442105981,696981374102783355927101626065835537732222,2436488466673677722497690833535,195868859424670205243167362,276870283918123871910335107,116242879109,2179035628556287330485604749969,3763492480676610742045980365465,297422908529501671078990490,22068380834827200363113491885986459,3773347633478683026015574561438,309521759464795296782258848,2436495720376259463445486867105,5709682307678935202979473597811628057536991914,25962752021863695313052498836361900,2436488466673677724694029636274,102821302963,696979375635865440794415236090395400508085,3783299521305122770042350047983,2080014525801965732134944946546010033033968,301049685988345562901713655,3763492480381408725488492253944,3109780340941191465814249509702,3763492480381300654490599134024,25962752096817538850997489246409546,111947453277,3179160593728676871368181158751,162184964378319173067663356096038966154,309521760167611944681116556,6179641674089896676930733490918746888931843661103122256783,113021064080,86177518481,37192365455337016234899,421299790298822891225249527295461533716835399930826331231366452151,3763492480381408776077034001340,3451287882127957124917244127615329858938224084550574911211391843079162,30551267058341058483195,252571575556705562627734122739307254783]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 40707289060640655634222480134422865329738373852233388811349018416111618225786925844342250661122674141455903225364125650717993342277992137661823605228439551142266142268621391413912758782950005508242125619870093216904790906048384754296253212504012989111461060601423519719181755877290914069441304703853537073690517584690449925079164323794689429587606744476591160940477742637305421660816724815203566475973162703883708590788403447914714398695534173611871645314058603784339087913702217811952347264599463816666797574544308078606188947474336859581568860512245217629397701613609343528580524153738921172723036400236069352390331885186351938006936625932943727440851318508759028175172049177939103200678180657414218689149057932629616491293141880879678447345828851580444990235139687365340438703846469356182965189350857145656175910600383117614057517293943773682863151994321975504900051221939090235443303195245295659308209774936334867629956529965923328827270171721115508410106967685237699310131607179622814800165533018281392732303398317686296588186528848809878036440805435689568444776383723497440721411927598361487624314339960914814336543084487284978075675522039476979157606309405341232899522697114787611961382434736449238822485349134693903303250167290277367595122019167596001449056521392794907354479686362320349525102456886800440919276155689950822951719185781633831690073713182911983218833754003837361901099648208822750836150965030244127784736944719344611382854378455131312345216839767053399854057463894215709198859939241939004735234988132330811427340863816086565887482389296992369199382940066441934802559993953380829181177165702164803932662478815739092772704167626396824482950368927138033441720905363879970678293328483166427851130765767456904664919107722057030701317392301769934098330848730003360680668803522189114162284929348683555101000134468425885056611395690945768834342911562132037883313777711782199222833815552265987256261400161589334676729208150901209937072702846292557230244618607835031630952018841718646365596540302077163441236324291620657016961871437515216725505703393429881629588795178849173265223788558592008169856660029864468229929233854743796738334082331024926195480601914264512261380743165497573273390188978542550437443199264718941700093854740222607901001660848198214997310832230891658528693741330888671109318184637052085743994389089921102298735116696069526606495595251310221307473205139770305853212718858870162445648847025843980310196351863066697088474539638947172379367231192896617669230974511345463536850400373268307450508439429526104567367550910771878317494888403958384232322260933222220025936481519780508402973042083649655053721960829624324440776827360208923223071968144189201675035843320357576010419410534265446025058477518381720935523684282401141335150439993549193179784856440172259462345179214203333306279076794114628198772829352863568114133244423848794536986511623416299161300779009191059425223561352143230518106044034573291579041547688769301429126458538376525041043265383877572989338706824896919080269952890301476032655591083208770106938234037414714885162506031583858380737780400846004132335532390426357256536401759994197022014471276838101375291822561401406699312023633208053843263103349720627508408622542)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [36749337333016075899938,257527470516024240295744601,114094019819,309522350517430315079472364,113020540141,110873253102,28558900526089675536221329599468783,241814238730091270764696816,109799773425,2080014525801965717620751525415156205393139,2535602258997712979467032630516,2268127411667032521142139196661,461828554846790343225611510,2416716485041508486718147040503,1822468994867658184605565195512,29856974723799011120428926998320378,24583548243775866126092999677252865,766323411707191597151570645361766555253854841540613379,696967412583903376551116235834102146798853,3109852876785534289526578058503,2466199027616526871086307972362,388084079850297972158829835,231611346997318608388455587757340867357069475750291812287340981533997733942542,34831632655246777521424,25475944477188039748974511996179729,3773395996563080669823899800850,696981373615926283982748220930853237167379,111949288724,156867484428278604078075700368811660568,3624823851101936661010415195417,696981374102783355927101626065837685216539,3466348180898822679940456748319,2377056458551455663814051927331,32470161148251430589733,2228553225847625515833628431655,99063207210,696973397761173752458366480077895551161644,3654553748068777187027413112112,379620269776376397172643121,37192743583977506772277,3783299521304906568672933287222,26043881735241000870702729293337917,85080896283817780883480220993607144766,5709671402691565407028321741493552573827749186,696981374102783361978372380764608531010884,116241962309,299849023175008303359235398,696981373372557184243365230428445708784974,270821816563995768230221136,85080896283817780883372101615322371412,2436495720376259463439580763477,23909826915584906827095,297423793991242611088889176,28337117550869238256986,302267467254038449236809052,33649779844097590302046,35420667275173707650400,36601258895891119215970,23909718829193849738596,696982702356688631741398027796764844823909,696981373615926245292694270235690526578022,680641837828544597238070203575607013545320,34684040540910610683242,231612230407372661916798533994429185165252449804201261044192197835888008795501,33059484033738884519279,3773371812585659403318149387632,23909772878986988361073,32321614270791040505203,3783299521305050712447506158964,30830530399283615339889356766090613,696970071039894946381681397786508253992310,25962752079892577412450068075025783,2436488466673677744489534002552,37191554706249824998778,34240472037204135482748,3773395996563116707419159270781,3763492480676610709047746139518,301058836672403184003356031,32026394321216353146241,25962752021863695313034906650318210,470287197922664710911759748,30830530399283172113628429471356293,459410703171527897864082823,276872350151616307126080907,25962752021863695313052498836493708,22717170368644487329783666496935310,24015412928616427339378711030011279,2416724952245188739340851320209,696981374102595161235836397127582000616851,25962752021863695313052502594983316,3451282950234845045740623380358471870001392663938591100238337490195861,421296174957978442650025090042144999247242778988583253040646493590,3451291176351585448823385549956883644447476364254475779274308064810391,3451291179766843771252462288589195343285613685669138226353734308763032,3451268136475298053580233493533973439391980474461411971653688209347993,3451291179766843771238577889213745026194574361192512429647417572758938,1043089252487450515059187687945793672823146676352176847490633011495192778527285938920887850395,421299188677877386597151146742635234899102276270662358274240058780,421300393881410580839857803214204490771054167922907695368866534813,421295371390864625918057417369458694302558037087857867628314269086,3451241811214865812642120900881406923932326882178506771878407606539679,3451269786801282547683767776224034083312785876875457991383709447001504,3451282950837741117332105015977494542116825738762383060022616235873697,3451291176552575315979688411349180986393178663695698721408648337593762,28272909951363928014548271522740146334019288576716240758022603496372999587,3451251683036883541190347821301379946077671143070812598020075758720420,28272909926677743455619383568433047191231128142742951609711817731935212965,28272909944782110603455176081110190547968092591318644238303273073914582438,231611678119347365397548632604321431285318659444029064125299582964215441692071,28272909951363928235203683068342069065805297452417869943291401564459537832,3451282952444581016025965843002555566450434454631024987765196524524969,3451269786800914682903445931268053970860478826310342604415630904300972,3451282950234845108597982058734764778378530366050354515187259823003054,3763492480381408751883483223472,2228553225847157128276899796401,3644650234838908650420291540403,32174472690159508329908,33945143970446965806517,34535655966783267247542,34535655962384952006071,29517817271173190391224,31583672463447323907513,29517817271175069603258,29517529023204852635067,29517817253581004346812,232141651671581512439567805,36750039967126250624446,36750112020318482077119,285340291935891636538873281,340930363327552033328272834,442483380261475680100226499,336094070185633119124133316,319167042135229309839873477,324003335781555780356019654,355439244482743809409619399,355439244482730615270086088,423138205676134613663028681,28272909956299839011161560227202982115744555123558652252691675166985852363,406213243949297436000261580,297422908529495076428682701,308303240906033340366493134,279289906697023172663088591,297423793973223807016080849,3763491271455481050856539723218,236630168396478300677392952305434891731,493256788495342665231177172,493257378863210619048629717,4278463442890525758129441543638,4278468280955347790035913348567,4090253029095270880087980479961,4090301392622498481251604567515,4090301394983969988251246466525,4209143638755366494641562392031,115167761888,4129915476241102157048018441698,113023030755,105503954404,105504216549,475112864947218479671547367,475123491568991181428037097,106578023914,106578548203,484794307758040261008233965,484794898125908214825686511,108725245424,489619974782594029768021490,109799380467,109798987252,421296174957978442650025090042144999415602624331394970426927388149,421296174957978442650025090042144999336374461817130632833383437814,421296174957978442650025090042144999197725177417168042044681524727,421296174957978442650025090042145486213240152600051229559344240120,421296174957978442650025090042144999276953339931432379638225475065,421296174957978442650025090042144999296760380559998464036611462650,421296174957978442650025090042146135250347469453504795871385392635,421296174957978442650025090042144999138295584196277301271163278844,3451258265255759402189005537625263133812840147136920643488979780802045,3451258265255955597537196870492212023516651526757854022496170095842814,3451258265255759402189005537625251834320190675962114099083710061614591]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 60822876685148414559090276180455378138771037541144980066865530797080395634949298948321152924083766703977526289166873183628724620746687831753597699274745126875866314615516484311566729906605048491546607762897412230270131127427015171864995935717034259525888292080768351457886870043458384774585238108278308291760928136959184412874642686428525961190242093069104599497408419343057148326510246060886890261796098099808053809849794783258231955740801761493519218955264196584193988448425636461393376121105868395081397254558033703884644080100557705147466873440699287133172374575533884450185905793397426909405516506355496854551683958985651986626093315856572699823520004049762543970205898729737919447226002837197728543602710403569571824159462493696411364568121461707428414588770919461461361054476875887874253764777754948791423008476604521421981150504933485586351283610381428980661668675135772020556951913324187365592274478471768171429962032595653673523945829451406676647554712235743629693911281692770326519112090248906991374978507569038015319530943327330333504168456428875113815889326952340991555197040247142831819386237008364409378448022266207259763986067945075535236576772354744276792635617647713041623246884442814880824920932474003102092623857322122229662224939281108916166097861877123024371863216217986833059104600516776001779825506670425392362836243149050088109386369158451887341188125505160968216005107736048155546189178262817927610670107679270642820664327545006309102702826373545325359321761223801298255924756773382897789670079317483428175058375091453593207666006182254236314096014789002083802900649001202576972730383958847129035272653901463379663261680735438397999396491565950358183527241798713952508783934930266624723365426646429183503654098732841487105764299449334806838892215314189955479245437978420132681286510408810267514857508615519947833121074679818980698984656212010904182636733366643130804075945305043956346093055417121100317773925905907746886018246162083395530213895317468767707313956958862876757205712254196247107507598928180011623393136311434405788634257390827918854197719197352866523246657912670151394141693991349376789019617005321354704612519161875458387854186369334840021161433302917281329718045515200672853424925091855999365087101238671809287485053107717592801692472240415009800299678982173459533514557681507882114833026091693528022925705162124761696969580908769773242614528191839060684877096259633897612291664265989246716374578908044253552118274155295661630563612523656704960302292821399350132569893343504078338629535198833163847700842387657937635617369700375867818530225147331883351726546729453014975922671993470328105440923282313162091119685325607225160320330896671869589348958168268360593486659413483251701653275950795731146156041500748933957807984031875300871491445842912250910841662721802920616922243048840238208514582086887821756858909400444383623047798644011726061888636975450201328975546174684822941530031343313079665658843405331671634233050667974077126421513508978808462197059543803245248071183771523808151176588020447930673514651531457523748144516990185015580617990315149961502239355327909509060132179871449828689645402256494471816312462498251054142418158714307851791302976112853336128572498066289838184799829654285712338278889900340019028853500181512180324942393809480999012744155818480753906227785524930424178961089868556899295402739868475646586076747777919944038776872714134554734519210410189623675063775465014244974480509527074944653052216471433595977293350874550431613477167128938218829300930071794031869)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [421298987491916662904259120663463673391192983371882871855911441921,421296174957978442650025090042144999138295584786591141423421494786,3451258265255759402189005537625251834969227783278967552650022103029251,30255578934535570724356,34682797512225863112197,4863988760683451912,4863953572553266699,4863988756925355534,51426725808363558582018998931084175025159343357091648594417169,51426725808363558581931885979483731586664896143640328725239316,37783417951811477476889,32470161148247404025371,423138205676125801732085276,2416677798529620899475105158686,276876482852898319552910879,295012731564541987458782752,287752387290192793398777377,35420883269812655396387,897986070980790432665326748704344868022670013302511144,3451189148238760115436746023088236856808311350590852684676510938207788,24795342688717003560497,1733320387077744306186111587891,421295371390864625918057417369459505826723150383184796099804567095,3451222058932581874923426476910387050113048099180801480872410945590841,302264220284781501363099194,231608696066122108703307263332877214285244472230233284055021392897356586194491,3819512132756706877,25962752096817538851023880478266942,2416735833167861145145346496063,8544987155382669518882369421761219975175173320331991026615447230652331779562950505184986005935682,2416739461273719756116578145859,162184964378319168934655794120283395655,20447046011897116604632826269275721,308312981777792936201655882,3763492480381300689674971223627,1897349295007214056331719528565498541967152626666732815747785175096155819477571148,25680461966938727683662,504140958497269177328211535,3451269787604751581785884327009771835408082073512435664845094765631057,37192960029468036306515,286545674791597047582168661,167502525477800362327216208234809529944,231610021605867615746807689542926043162216319414247310101919905492588511532634,25962752021863400147115333083207259,295011698492852656843920989,302267467019816075650635361,85080896313483610685307660605618067043,2416739461273719753907621893734,27156778182317086840424,478748793378407555699512937,1881891329073773311748234581611,2129510768264001333967905724012,421300393979502268076687704905844625084920047150720978388816139886,2436525944407211570107343935089,2060145019929785945975989376626,2238410805652363463629657446003,295012731564508993519982196,2436488466673677744489534297717,34978377824552296486518,85080896313483610685307660605617280633,3451292827481161582663000999781528510608802939982818235190768683095674,3451282950235041279999834305523391352722591755237648210816298716141180,85080896313483610685307660606423373437,411048357058066173695497855,290175256731989884867221122,15543196621294210916583673811371956592041141370222749216994662773300571824381140309638,166173297343346817027320409715485775495,160190797717480926928280161294508758667,696981374102783355927101626065837685741196,15543026148196548479219963586810185735978952226665882447088191244621801895104771167886,34388838702500582397583,17039056439585241680703883554952848,28883389355890008650011861386040978,2535573241531253212169137591956,2387020430027524740010880538263,2416730997464582686614689027736,284123838835811646958573209,30830530399283615123716574652307099,2387020430027524740010880669340,279289906678997778231400094,680636517184281176642360187802761217316512,299849025048558531348534946,51426725808363558582051679995202431920545035695915040163403432,36306615475246240863914,421296777952114781874051278733666645793193571273527195200659035820,299847992103104139846981293,305890702469599640033040047,3109852882245806566348700849840,3109858921414632362678089488050,19148892559436573398894741836928691,2268127411667122595333709862580,357857391305911442713319094,2287986436843855914930518726327,3451256621960987091125613553743612465885857663162316038885327697778362,4107742508908418747,295011108088942715088803517,2228552016921805903403476981439,3451241811214865746791606869251425503931370029243666531411837423359680,2228535091960079097015898347203,2238416850724183394544560215748,28337495925805704812230,2297896001934901052658784933575,32911838036754411624136,2416724951802412882353000191689,3793195785555478722275456653002,303472260534549017392715472,1350403942564537833399225782042702287705809,36455018197933184128724,51428074437366421970135224784304140799101596085473200727037654,34831632655242214119128,4129898543899848922490707777241,297428959638095568348845788,2357267556533577324573147829981,2535592586705766480249178592990,309522645467170511610943202,25962752060549764262578405214033636,3109856503562993133419739551461,2228552017806835285577062618854,27156489905753658496745,379625582438669625524033258,35420775183421598570220,290166990302589734903617261,3763492480381156550297638573806,37192905966481298560752,1897345678823412162722241999133081003084555372953560676217149799971666433532139251,736385646435851453441022134830014390995975022057887482,259947093583189105867265788,276876482852898333780481789,231612230205135219727895866113228402985096140225131324482745855320949582632704,30992789678531565876414268742539009,304684728399065841694840582,25475944474770040373656479777920775,231610021646307533337053011085664764568983100858328101586021984446750865659657,19311171596153290128352630305920780,1897347486860099138752656265841210578614186204721566937939902282050319769214031631,301058541308287839143499537,28883300220580402643788181124978450,256315592730823900019005203,229723062631075845329590036,34093618750726335108889,421287737822114271904167269963895655662306747783194227197997389594,2436487257009826217531498338076,28272909951365735231336848292937539051653037141267502029319532607983490847,28272909951362521355248330312386455135444047309325611287481592540015531812,388084079850297963568535333,696981373615975756849193685345395262068519,309521760167550372834744105,3423140386208716587,309521759915285021760067373,257529537037775644066322223,231611678362008281179435501381246829454065113156940072432435156845488239974197,3451251684643919665163953513730276972628571365380767191106688344561462,3451282952444777241305710708406391568667725961072337653109228821714744,309521759573011450078992185,261155133526676654541412155,222466703393909317098968893,28272909933260364286670804858361574443597906562150953665911444293551560510,23204334450932379557535878146889536,74445774203715787254945616538280204097,23909772878988867475266,493260478438632557954406212,5709671416650001251754816520731342320740636486,2535592586410672580881959851847,24339485793635942417321298967959370,3525804365175551058874964514637,231611678348552993829772510251039491232735131008782295601202674047324029097806,309521760167585557207357263,28272909956299035027211948438851362683116098824273818884382332130061358930,299849025120701885950760788,2357317124706043034587751716693,290175846811662643952752472,85080895838114635599865756829499791194,2386991415807583766335438624604,577178715886279451109385750502753301632862,270826097397773511752161120,3296931827588667238,3763491271455481086040912336744,95841326953,631635859755516942799583184777927449515883,2387036148129485328603557599084,24339485793635942417332290862618478,305893801954896804196718448,25962752060549764298615998326019954,4199247365354344507983027771251,3451189148238760115432361295157903127168307652806813092786263563868021,217632328424945755207800695,308303093296051953671116664,2416735833167915194939288622970,305895130138592277502957435,2535609513438380717724418381692,309521760131583148199024511,1897362869031346128745509854896589465366040571000648798121204243602593943257520001,24015403015424706445376282373134210,309521760131563356989200260,36306507388855183972230,309521760131563365848553351,2436557382677474330519436203912,25962128096456822802563099775244169,28558890586300848794977315641628554,2535592584787124941598610724748,2535592584787088910602568505229,275661651120449283133970318,9087618902005669670419954672146320,28272909951355892662246995819081921886008636139158700288811497820452722584,3451282953046373615996947687143802044781445653815513210723674902402969,2466271568626570575564973414298,302264220284781517201020827,25962742176372263129407868882032542,231611678348552992824627065963031104504295292843929853973097612683997793916833,3451282953047182782623087196330783375710395721081613687591382155696035,2228552017807249618943145875364,2228560480287842803958927628200,2941424122671004531685369845673,35421784269035560474542,25680714304861597833136,4090308651047897043032960767921,3451282950837373252551783171021514429664518688197267673054537693173683,28272909900349067936713489772555534320881640590544344700994509931952904119,2436525943521749829172438276024,615300976753017211059428764651775691265978,281713809660803582755346364,2228552016921805903403476588478,15543241078219141144405890711349891959516637491416893298560234274775339685158353016770,1897345678823412162722241974541315524447594805665414881972375593715103723370747844,28272491986615712171292093699895151779400204947317653463958356690327738310,74445774203715786664649797383481399240,28272909951363927940964539222091408261002668239558506688493490105207920587,309521760131528181208061900,257528356446190115056555981,16414045439516299805913073099222574590314289106,357850307612056555664676820,272040779520321841877620694,67797524626382444011397843746247808984,3451289534463104617817116158184813438204198407179427963302490867668954,24015373314535170207209913720805340,25962128094038823589387852846208989,247858867972308196580267999,2436545286334863663240038782944,1897358344025342620608676897244772498359007332626971894857422481896275569962031073,281709381649664939238496227,149555675508627120747522684244203804646,17850273567760401094982950271293415,217629079942488143663765480,1897362868810382400924226609601161935222897056220078848335153114469102319429916649,127329866736474418869837348792279710181811073793188270553277453685959262833159717879453676,223678285904736399758465006,13630789516704225927292148277975024,3644650234838800546445638768626,231610021646314121180506278109449521196145441051693488038874660322132096358388,243021246520722781740603382,116934137487897351262507280430648749831041835767803,8337122985604165219345747296945047621543321147994722670588,4090301392622498481252409874429,34481304688683962324103680413308926,17039478995369703307360029944954040789497190399]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1441877277497658987654445262901849656206097700871515966480760317812041127602765502094351411452690043806659656257421560822624892653192618064351578189991795665114171988651544814938430045632933500914931367503139123409070303872718500307706078874119744024619596872059872429958854177603368742916928950179561672137167958864845339631994433307983806068351485210715556946994696277532304674625954184566294651462282550939502541344403486242012566118635808504350315642958270518956860393616814461391211600741565770051503845601760329078901171999802238167946093535552389502307556320031611858534689182042758416243175714958482052501453056071075598001940178132544758440364858804597549655317956454715614044471709806663790902098812872722924678066294836814394325977700909666463185260542433946659611884804640238174174636725447443744680039290188777891722413238277603501163461703170548054458998922746633877507178944683798739085424109000977085236432558678427276911595464039678162024996291236095303832452776543060622947434706168066913710615392093316923282805530250812293640550167342394176022901590059519122478370263385318343486872198867407092171000371257785029746285329969439896719636139976088638258628267232599821359732957009542057268783562537828961195140422880674010948707381881748587415411703024783176180256566143694380541252664411474651358355244315537658251415298828489316453489576987746027780261069421933824888593724678766253749064100026640151036893904716078824579021759061421429284229888337384178781034436350990138002461602926565776157674420146489833043710116810587249855929684340972947421198186384621397776311539470940406176933104911492390896747139126957838355034012771884966429976328061257697768120933979554256400854928665766020314708942249495918662478943374644294379739183150296947083186985976888541963651055767353544074386230709492637697536689329342026675392477446733778013018703102915050400745440054249026934090695869941839818407340369132768211702722068192059461412738516119403038186933279164286325821795905254822781030716935830093964306644235641336685788394319826800183024835757222111207609713808536065251372060450718353784129510707284796614559048228844375152688031130261281355427132819972651047455167821662559630693962968118674551411460019509836322905838160122265438082001980752352762229720026830151595874990428021905246581588906841331074275936800780541122062984835397908780258753025746048753198319620554769478772806900327398551672027448133165075508353064974709292329168660937612925641494768639325911025387163709226963323587376857225804207453088988099421830450659577769933833614290229990825058894936197495995870915743529725353483340237546457017089247249212304152529972510672145601095420961808113547109710134562276582048494018900176058943375854019355281337121612735085494638969121035716459082693561090434804546915111045097959257489556595363177470311012877170046152959493224010489873324342874778422531982810288343098000372743133994109449530827780295370150191406215096413714965161498892647251604038993560846959016215256331716622705520632823537579087946343520474854384970038026584489122334413846812219365134400859001247332823822810048338019614606296981974269476726003045345795510236318807870079819475350162585905533063824897983169179102230596682681566540751780410321028601962611616927304369118037478975761573655245050031738898008305730297149165291739093731535615632907840628130149542803671491685772641951611515479746381553586460977380759985095354671434182177961072857369956894114891907113945723897700789198184475315119311413291179454359555897192927296824374707636240479469306662996440986414452889698556694710267958934038456451485642227966688525946362896612278013777308989704709060941301108810341745645939404740910071886616157640289047055507279880819379754473384785470384484997394007351137210480305988434806292820527920109212592713477886026919008903299191376066010864118156123362758409213530)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2080014525801965735761722369358898293807104,24339961188000683932649102191532036,162184396411408589521477366148541585414,299847400960540079474612232,37634654943364911503369,299849023337181875510745098,231610683769069984385702591417291180858682231419607404911772247486470873847829,304676020346983128644851735,37191897052389272590364,22717170333583424771511195684870174,37192960029470452226081,28272909931616466667393857806482212565323038533218878635345899640237496356,2297888753102746234897924626469,469077386569258153084983334,37192671700111676971049,304682366134969280585013291,304682366351142062699190317,231607150074940427617018883938989981868083256959226562107389581847448046180398,304685908918776304997505071,304685908342177013692110897,3451256622161927972294462932481533037251597179679452002164796093274163,6277676490278754709722439069066827732497185804470845872180,3927605124642084917,421295974385000965142083606060980340848508829372801809788326811703,29518339688731844581432,51652612997558112589881,35421856179289668884538,37783417916627104864315,37783417958408547637308,3451189148238760115432361295108899143261703051778404889798438240557117,28272869506508619188043886951516947720592452638188879240754506497680382014,442483380261466868974721087,3763492480381030368143943833664,276876482798848542256011329,295004614078322860752017474,276871021877967608932833347,3763491271455210764510153840708,3451282950636481477090755532362489257036144467761578719374063904921669,259946208121428378947197000,513811036672437910421018697,279289021235282238562310218,291384329711228145885452365,3451282952444286776882119592347196610919952395599057087379705844635730,302264662988605082016061523,305891440501511969968035924,3525804362961725590651708676181,3525793483957514632296224036950,3525804362518949643505245526105,2971128636475674098945734383706,1109328479248702872074074789979,231611678213728577121920751842384557044389356598967104656890333080974062426205,10385752507535460148077245159086176,28272788546029050828329841979996838380149523834352640087763683379787503713,4090256657200985375872209492068,10304553583165017528449757380319333,10304553583165017636569135665092710,83085918475211070374034408184411723879,231609800642101945648517610576319650709739526943550643140477141952702245673065,9087618921352024811390322480584810,85080896363065285472934564519535351915,70456386216586847059251190246918002796,680641838234351290371258127511000225192047,1043089252365929948725737128996538917599684477025484708656852447677661730712992372108979247216,14274186705065594636536533255694425270048954481,128617809089700860333219428829049656055407378110582,299849172784620909687478392,20203716508109826863525316784855161,29856974723800044516414816594991226,2436534410725430145565474986107,2535602256193681858647042824316,13381645019400914129609886366946804525267851391,1897362867153653177416717672334916838387014337219704156430315396703960754512369795,2535602256193645803446979041412,308312981777799533271423162,85075865770822369042751486915555170574,3179184782133857213492353767893,5709682307679746836090565971475291517052295639,691534862065506381993547226121776928299481,299849023337186273557256666,37192959791948825139676,2080014525801965732132583763304575209904605,231610021646264749816828148663821121877803195873253289515750975229472120674787,461828554846755163417287140,24340129601038762807410173771127269,696982703574088819461061451322748981090790,696982703574088819461061451322750323268071,2416730997464690779602815687144,3451250039541023319183036451059717351828286534308082906124032700488169,35420775183421598505450,2535592584787124932802786138603,29517817271176411781612,3109858921414632362679431141869,37340497948865331534318,3451243450491827050601975071340031805015946701930203833797993038617071,28272963879486592319222467837742559003701136940470026438632394131947035120,309521759915322405422930417,430393531643407235837729267,1350389322679107626046644106750268573063675,2436487257009934310518014188029,296213834703536110908840447]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 7886929742550331295092073535012372274790874589918234445576792828412939530675584947800286846699768721790595087528465280441240159416879343943536534954590867831942334790309241293622647757650947535469231098948858981830555696043918274271558519602882355536530820350551905812600707582009191154903401318191997396103229065347632432416476665444263294222505056265281468692969381141804742674689110912352392859066516033525260972724144321956740001210690150510318457365935848842232700490625619225881079279270917068055177431638796834516510299964050948055048030020970307897255506498150984060552994816812674062309053971364553527553922667261512087634440071290382573018722598502023913877553539912883410607706058739812335590015008940475220516924817142494551264992062814845320879850951136239470472628858078217426138624855074928743919334036945168925589728838263892000547181018432610990106443765961526356764715191059333153633239802736824098283322401167956293174867096536982693992991334086497254206820636741479990766350928660517911314054866445478400142553200155600591166714006481392465796593276573001504043867601917817113755132404159364147100862569896715686075302167191271239757271144852052416416645662373946725661391250967605639111312378055165113152230165464225282561108936463093063675929535139605476241826987398772257348644699456361043472259471852933147467537273041462191324685788238637801246571488219788514522111005986020607766651931098047858158973837940041404052694594547048105996467704938745858254675795888812697471602864628570383282697889188456883536422355846285823905548487606374023409767967024912938669205771352224326306926458781305536663927356403572590329636189018536576583319461486624233566695513910383280400821182037036939949688350361003229677036814299087071731480808403941234687846331698034134370270195836464889522488243105996505061825921884909881224592553756162560011287034809989991778317627472568168969072363733854695775977031088931819550375125928385833457432520105362107499706206704180138794569724469995622551709348114105553202022149361731682990588807267592134210518971297803160571524676229801442911556429412123261265570920038804594360253639993683701350164913008165786873698518286511515665010182770356197843549061044989318470093969144624142428151764506289496487666403562211043329703095883043959594019707834566050595043172484118425211427264162411779756912585470451279200335058353865447561209368162289819898710091790040673013277704792128587209291675980162137953043757991299796103938520770958537500370184727993545245046870594325480467729018623565858496265557578214799823187581704249603871117089650230490076583191796620345702940286002772468080353586029256565502742371338545031711333898379688424545741134494303523422214341741191858218432109728516253564549435282699552924640437832759859534416005356975950807275449759837759335534639322099643521270367116615768394067793543148821664228744228896314294753897633777398983008189425883282973022421117837605621478102699919048533369222296484753763635946346613394566619076667679406172341279389576746191475626851145956232367821346080758875679840923176979371350261807454142091438372826884841260750254592704103528104386065314596693351123158024252582893903745431007544951359918841710025667220188865168638449093205823080)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [374785747035486605189782022,461828554846755158048348680,31288920899224704031242,253901135869125508853242384,309522645611314299606604305,680641838234351290371258073467804696746514,3783299521305050719057461844500,1897368295681047502979234705975328608339433273568852100319355607595931326777563669,285340734711847580704872982,308308849382854663074552350,30830500677841897104142951433804319,3763488851832612035582506211873,309522645611292308568742434,3763492480381246611295070231075,3763488851832612105955277445668,379621450331966117467986469,2436525943521749829174854392358,2387025266911683102404143880743,276871169560024181851691560,2505885649293406934004113480233,24339485790008722218605243905120810,150218342226820857967099706199779580459,231611678213731868733637160851590220310990255927913046074447722909248072882732,160191284663678515975019082395018631726,17201464286141474253042658635291183,25962752096817538851017276697385522,163513705120849009428325977458597370419,33059411971728812841528,299846662153944838734649913,28337333772033084398146,3179155757435102593695609920070,290175847027835426066930250,22433835009961551174220,28337333750038288898639,270825949751560991858006611,23319422911065019685461,35420883496316345817687,163512407106055497606972960848680131160,231607150074940427617018883938990115672554448142965411321699217737617082063449,1897342059106023984279780711280540250973993191731675103395856705454910658219252314,20203696714369596246749858442811997,696967412583903371714232239643079863736929,291385954105731089848113765,30911650134177464061919854301977195,2416716485041508486718147172972,309522645665377289028508269,2535609513290770771524779252334,24339961183164980852353369560455792,20771653681523959663336487344151155,28272909954657346947745857498600805660528058748831918593670703785977485942,231611678024987552062521393323353279789698683291585522143554287492494131632764,309521760077484977357625981,2535573241236033247197529086597,28272909951363928235272526737726947275268477684421807413484867338531936903,84416120086088964778120943507185506953,25962128096456822802563097896196748,696981374102783361971730724138983559174798,696982703574168062131423673033407901735568,2436488466673677731293783857810,297422760703314519340653204,461842574390338157274929813,25475964284228668315058910382168732,1822452069906255648387078724259,231611678348533247774790416634687380941739640173509643407560273177504594172596,10385851605610567035968202602879671,421299188211974795834834855476059308836622457038218011681716869818,304684285785520993186749115,279289021235262444668558013,2436547711122496689609221282494,299847992103141523242326719,3842681952546502449131768650439,1897362863067509295792915330501948571307494399236297678834886737869966158591335116,309521760077504764539869902,2079960525695456534581293456080,309521760167611957567560402,28272909946427615430570427295752989851210931107873720987206861297286552275,309522645521213707139390164,309522350535468914121022166,3763492480380958365525756189399,3451282952443771849399826333880900474602329862854655012682027085765339,2535602259293131190792571591389,28272909946426007683284712185876935208339193078063501426048118410374978272,231611678119342428883876668986195903123414835518254409200007367271466055146209,276871169560024183193869080,162184639830051325739460424228714715929,15543159554254281585761168065926731845202173415432074376598378696045085014109782973212,28272909933260364286673799109974942287193056928392909233636582635982986080,15543196623104124919032279332631945958039670673212927718380649840442102397271864154979,2387020430027470696815352224612,461828554846766162560097126,17039707665120274088873382851348301961787218791,1747775317402283200554601264791981019765611,2693850619857224027070871640941,309521759915375181712628591,86176734064,299838398426915574646610802,28272909865789053006208915788598584787577334872221961957305796921436576629,301049538324314381729176438,295011698492852656839760759,29856974723800339592247008747101049,29856974723799454220641849069542267,3109815400085126236027799542652,29856974723799454220597860818656127,24015403058946036005546125238115201,1812555803146926324958976580482,3783299521305122741461758974852,28272963879483378958061432150405328996219969521483824170186791685440576390,2466271568626570575566047320967,1611772690796739544946032941668494523767690,295010370147117773816503180,2198841455831238706829390715790,3451289536070140663967586405968971673972099494598795340614842371709839,1897329391916700649169725217802150841408364244270852968169296107058368172687235986,25962128094038823589385652212341651,3109849250008075445639591140244,2080014525801965701904715870424972638722967,3525783811222792113366019251096,2436495720228649482054496197529,1897311299071433049006505540852904826579952259422564646617051183521758935966161818,5298050807832922833923971605844459467445177163331204370422679837219739,5405890594501525393102639666192537990139725741021366660347094278216604,5459810487835826672691973696366577251487000029866447805309301498715037,5500250407836552632383974218997106701229726154138555367320598194068382,5338490727833648793615972128474988917187903287603311932433976532573087,5405890594501525393102639666192537993871996148659663363636735558196128,5244130914498621554334637575670420209830173282124419928750113896700833,5298050807832922833923971605844459471177447570969501073712321117199266,5513730381170127952281307726540616512834274318711528950271508719213475,5351970701167224113513305636018498728792451452176285515384887057718180,1897311299071433049006505540852906288259995554572183827004001391793579604507237285,231605383187430792115051945904896054864408607549759019486480174490005687147430,28272141502371922865606926990343756697314205519546510646652215745391598503,175073321990406891218232012641071602744631925514124725390751272846726694254413893419080616,1897311299071433049006505540852906288795278780198968083385911956315060238559681449,1897311299071433049006505540852904826535377995603514628338763544073033702441098154,127326405935048126770882915456344034023873145988067091221723127800672304916130741606292395,302264220284781502168406956,37340209683285479627694,295009779797226828402891696,28558900526089675608294316799990706,165508845783010271029999256279255358388,302266581756288501004999605,56375556011562765327286,231610021201420692491554414887041826311695860024528139041946960770090949680055,212686864880023668691468349528762784697,2208736510122649265711853345723,15542774161993179537461293390666996339342968843854769954292007472355967175750204988349,28558900526089675608296524681812927,2109703727635435256167126375361,164842446616102005132628977885848902596,2436557382677474330519436303301,2139382853850607218198875577286,2228553225847157128277437029319,1897311299071433049006505540852908846824557522852626156382012138718015143549279177,696973396706349789276969820066295390444492,2466273990020326920764349258701,19960198792695831695346800077249486,2456330563051509231603507010513,2535609513881012426525422099410,1822468996195931855299094813651,3549170796561996756,950852806093569372071737760727,2129479336930903436314551294937,302264220284781517737892826,28272990846016884637191345663653064716983106274486488944363567698087943132,28272586346429047198531379784417540551342933367459435361636483683278396381,309522350427382523064327135,3977013421142541483985287866580497564436957086626716318848602935008224,296219591114641966700993506,304685909207077049893395427,1897311299071433050657233848441143894873047630502095844644462657181343394435603429,1897311299071433050657233971061741078672401084834592597266934699933345272904981479,31436566948994058132459,696981374102753636903678039636835883293677,696981374102753636903678039636835883817966,388084079814264776556420079,15542774161993179537461293390789649866716775864064659970325487682435562081222664985586,3367337155829752780159707651059,297428959638095574791592948,37635645818847963880437,2228560480287986919146734951417,15543196574248925682750802728635308505582338730613222203804137631440376831579811912698,304685907207250112625548283,33059303885337755950078,1881890116605854540605524745215]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 3866106054694278666260855022629347436753530967178423994466285504990091152050030699923603074092921711274269363933639398868672533458012528303581537774900368197465304388329175871805296911532281732992603366457467952937133581846893011330347380894233035457201053449624243747209844248668001494768820894327495292042283715348206582104439559885508207920580939371828249808387357205414567077891750715933441986042065048134324030291726457146888834474488742098750839782484300574274785295388028528437287570951493845954329077633501561508801538444093986652411564052733829023005830002571756612083159386710559385432574050752051830462891175943164184741414126124988017145714704288535396018803144590290301863274277609410279862773719694491827261563920948521021158604001422957201262634863798679544057304223673501389982569396746397873921819858457307064949394114628460118882218671266907986964271177674373115543049547058112233384994478905756688288161898900567284876340114766368151883025397484237256946737544613440118366396909405295690168512319659870838209430243545060160626496500270463361426986461554330400823217626034234298087806314396963477199296322372691056595172316736187815976578047788693154450601657844855706033877053410186641466581588643351424172243906665036943139897070758075989701275587883216566782866754603944111224614170186197319001886328443337089692077072321914296424262460087888293044541234179446652766978368075086996544168373590497636195876214733877495164520253441584602608394954153661099994822342545001823911502782114910761159099132737183160313195350226064029800471412484781549557055584569902247880950383508442461369105185624661823770885512456242938991127510409051566466760347812469813169478085602902996111051010249422942117045736982698354018635059662665715992145603435922236848795484548185022364752714550998424243764327768564885048673724761616588554517424847438266112215724271494858845756745799646737061822595451948477152408861160957145344933584995216173452425895486035822245902883205578302942896971423577770360011584701618407018702945189078370296489766313644859250064207302005666640275314177797057724983309090903481991167270878062611094360128364838940482916880009288285033609678717870297109431823232752026606527374304084405335195191837060997642185008658352999734093288432258789489390557540107408957265094295131615324072822848079535893889925204969419109226049073358394691449479594483554133187967473650374428448441397625316107767416257649402520645162080260215663064496711958718293169856997050126263259888775666468265346168950042516119372896387820478179043440391004013854794778372832257137981177813955470138832388066570320356092213938997432868746339324838956429708951501315646578036490038476811755941719256416155162544160572930928470005957336035572365426352488751274127032556642773603503405499571145463132336593005050632230610294902952781074333748923589752395475193411328650170777002594402737853187261360369543531921786373229851389595830997547160850030606170858488739429088580669560121875104413413474666428326657814536794143684538275310699512109150034548945927871534776408383281480334000509216741772398618129631821662668904663270457350216809462396723137521410543855601499229504222952812356945710813972448807551896767465706157508304095909088008404979092073844910531649009867454576210729006277991201749294993570056966946248971739308301699106531599349296132543927193818742008239519755798540092317865806494141593694228068986742990799621061196142513127419297702078054945264410441246792150586602952194887464788186888578986459838945737424632352835154625419881082184126850087271144534642793120390979002)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3763492480381408787072150281219,653316735982327162294104691896789395604547296408346088529348140038,696967412583883564673603673563082477542407,1897311299181901435416892366336262694352772206345600175013156316189031995553520654,217631442692999842339888143,304674101705382887438457873,3815253741139637645217285776058379784127404627729769587251622553492501,85080734143402544896157597950016789526,3525793483219698919139366247448,231610242596568548939920099506691905714379113356848295641163323813584101088285,478748793378398744574008351,275659882034579010687376417,297422908529473087269968930,31436548934595548847140,259945322245334287285591082,30992789678531565876379096182627371,127329866632712037956842918177851734970188490826687485802885092485398229354507449973251122,256314706512447442462743603,6228816243121226863909629223116287410403103902066188360762,252571494337902819915676777259990654012,51428049893491429029835157435169070853704758441721693673528383,4107749086650342465,2228535091960331296396007840834,3451189148238760115433457644404242325972589138562236356927358577843267,28272909865789053006208915788732400150463121839706155645541724362957560905,33650104057087244508234,15543196618580775536815713878835329758630550604928073525913033042050425969898402782296,33945143970446965906521,309521760167611957566512218,24015472387221949565587707439225947,3451282952444581016025965843008001415496504357880100755960682658569315,51428049893491429029840619234788682354781716639053918630222949,31436548886215157980268,252573441568105699873661650736127024238,272039745962226158515559537,3783299521305122723869572930675,22716853391916786698027702912457844,696981373615767788967370575634326090685559,257528356446190115055901817,297423793973223808626891902,20122586822542685313593388487679104,297422760919513692418055298,2456294297195490198988742466692,2228552017807249618943146269829,51428123453277756101730513390048074570273321620242001414233222,89162127092199145417986598714728635054750955609223,37635303532075701673101,309522645521220304209157262,31436512846421143690383,232140323704228159728262291,31731696813386354171028,309522645665370691153435797,309522645737428272843037846,33208012896797813873815,299841940490078486540360856,34831578539479455079577,499298908349729660140625050,305890112173789270858407067,3451282953047354520907290861538933993563046583873131576942271040756892,259946208121448173377920157,301054999191141112865397918,3451282950837446812338110242916862407390626317035711257653149923974303,221258367852090647583956128,259946060457416992473521313,1257880076069948437562737532066,28272680742444085162172559519116986981574859491014074443318090215909137571,10304702155311807072201458337389733,2535607094258377719380438391974,28272357186882376418093125480833732568512612555488639886317429901812472999,85080490189922562566457277885816675497,84416120086088958432477013146604674218,83086648701388798739528118722262113451,20203696703488673520364641367891116,1897311299071433049006505540852904826579952251447115472936036068402828024383577261,1897311299071433049006505540867877180995700178718830562783873008109809824099277998,691536855907311857422093677310971521309871,85080896432375420562882314982115384496,85080896432375420562882314983457561777,257528356446190115056688306,253908023169185266345754480522927447219,83086648671663730686843616574586756276,83086648671663730686843616574586231990,1897361962638383952432589946288546437199566143748668047035533665060300835358416055,12489898257260267394153936120323303738756766904,57422600641804493568288770099894397690153356311774327530515040973429711562975010181755029987557034503495278697657,421299188530832643557857158569647896295210586122740455808376937658,3451282951440391968683864376554535441634963835515774628014425619471548,14168810935221840747710,28272141502371922865678780624402636938001653015048672670456618502046784704,28272950397867553319325832088250860498264108914717014057762935644300811516,10304702158946405968573386037042429,10142324030199653918879105344380159,10385623761771669292130675460709633,9168609895973645505203130618912003,2466237717670549623838492695813,81853548186593037870064481060550849173017295068422,28272909951365736040503474432402053773159181260345707421659407206399253770,309522645665370678268042510,3763488853160777663870545042703,1897355626061931963530701381859265271446118052562426206333153950172913538252053777,270825949229279794121284882,3783299521305032704646066969876,232140323001611660530687254,5149866562522605894808111790424899906361980267050694430933164512976155,231611677620543922226863441139201501660628089360271989201644142908000676781341,301056327572893806116511006,3525783811222792113367361428767,15543137288699236176858745860340044867864914533875666248323943391659799653939989093665,20122259995491243817070573943299364,36602447800010035338533,301058835699517911549025574,15543196623104787459721628978758090378317109860013868712988205310558210693080324414760,2476177510334555939558418128169,14273783727005042132313733787464594959920799022,270824178756111697895529776,203121971530267669343771954,264781763735840319162916149,33060024428309432409399,35421207669744255016250,28272909911868001572472996815209204089306179416074126311178014673601994043,3451268136475298044600767433772905909948540862252569098887638665305404,85080734004733911041550745019358289215,15542774161993179537461293390667029271360433458327522317727650911220341062205559741760,29856974740725743986942751649832257,19554233678300153738653375117040962,696981374102704114470388257062384223165765,37192960000873484819783,3109852884902137712962876284232,2198805188056506154966439501130,3654553748068741149434301128011,231605383187430792115051945904893735303757137305901263054716452881203290316108,421299188211974795834834855468081506903411696980994574291427401037,3451289536069748345109124738421239912825642278601453093025081072196942,127329866617856274647546175369469255653946621308598864359724749734610787504715633383611730,127330170300720911378118440634392929264718244659352366329416085383121285304380401384856924,1709766039860482061696417324677295856557406,14006403423132898435764934128416279280176995681,217632033277260507711708514,1285060426521840917223159052494453521685863,231611346336720922387034315808211503252038687452367682118649534352947758407018,3451281297096645438340944368022288242359318792620968441252386245614955,2436553755900015493231129632109,2297839181240535336191007432047,309521759861312194974883184,1897365583239667541316342612685863402440813391575569625927442996096940843411610999,28272909946419378990283377692617047006773361736808445446881463681122999675,232138550943073136545275260,1897362867485152716192200318330832986476415833926156968253425642904967727631736189,577178715886418113692707796806582042566014,10385851615281973592885236000529792,154206675261193696308501428277889604993,3451291179766843780218043948974812555638013973401355302413467116805506,2535573241235889101223127457155,20447016290455841378974566117940614,15543196621294210700869544275787760538059742538690519449278856341792558219499251604876,295005056854223827994549646,167502200929530090801243688399400017295,276875449258699078823484816,259947093583189105867464081,24339961226686310358480019850042772,1633520203991203449222598587106171349802390,251482546468226288100482456,232139438260512621669588426,1350399949606480176701706708640352464739787,28272788620077358583119477156964579261068482383749208667237789479611047401,8544983074346855836720584604174671241623397036491168072858271726737587666430970467416016543981035,1901671768758992858270928248300,309521760167611957562351085,275663424097785897677528558,199392962369014254456686341409119444464,212694653870100603540992910997746884081,21156353387667099206435035482834415407072309893522198142736004545564963198659135412157068969358133330897330031902290563472895]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 117948949310406956784491213036770366234287610612870283965170316189469587627663867242999725466523627159248453522812259087735243593154313674541522940338004793156900055820052853171711553209598732424612825750159700876522449255628481448130599262678584898223235126364473398936067440659709504148034452615636559815023720778008239717463984177135499470932530790685997913125024637271657598625536085006946036551736213353076003037414475134940097716842158263144911268480030256269258195763620092467541663301631573858667984403380367044215221821620360447845473971950438707072364350099960385139565225970477783195349593940450195816545120670264341187750429651396290341987419728637786059028760797312333324434472744611755075851003835125239339710803871969293936297867883795274950740522729498318760962355003740852682106239857258426805889996038462831766134934965125977023964309808073712600502173302312790208284061725442592847357558709747967134096375154236993925543846063250427178909749388345935125959682736449858392081043741254458430353712272582902177666694594670841098902852743187685813626810415153086485263968900513203909604686919672546386178286858654060110174657566342156833557429061847525996252354544573934343740070701933879899547555366884818082910730274359720213786073701302783932871283792301810274101133696272328385715751632419968049873936151580820718422068686431647251985729249482498537181724942514194977405280335093176705981740807706074269967422315896037237228424313911455058435345355303132476289853566448308495334946571520309198920015941630201627666278708958364755158094783803415964581170194796708287440085818832319158272867213954379022499418969988630499469439725866329886686973925429527931329797566704635758652722160746322538093178969168955650436461228824862699575841324074645067620775964024946552606143535336830313114808014177939934582931772499786621516232589365761702984480321850777326587418593659049284263716829460020535657975893872515280846289651065521491829983640188144326720694196608514256886188115623253862330067317417176277689738581862543375092111627980337793859675050635050380644621544128638059361789218669089421967938063403796873407941744948057486825107508341146472180306359633410327025243302115612992639817447305355046565238326622761541090210408358943567052474993890477427775606919911813737885859959633497179057155407059320154080981599341659133280859743837049475966225205400565726057037713755667351606783689165647557484631049270803933931346300691928123679863901383273430674266894529555260749785146741945077549235977530742170058830356032226035765112948898189783043955565017886226203977516643431278108316440935228077691160769092160588846183424743587791748721058625372611013300885341634608345471020583101830897379593416463083499272423128247483033560952845793487368462010174284260307716088440142686882256407529494401805125519662416903246295540775723896226551660914811221297748701868215599296887317693904961601095453958422404737905247850312735240555065016763404289972001703707499138287304401452998476428824195684954532337104667948229789986849485273054591897161399102334525734488481818139422558167707789903364176135462631535755821129285046197795581033631322367487063958773973545127932964036933948955948434405717231118936272365142300332585477152870636053857718661437918436275495260639316062580619863801636917464152573104317060758043354423547333159619111780317965243455508229783775481683143308396537750218460525226455538106839494321660943546512488392301190847470747663724565068848389110871119485450053909023228996729970466)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [11062481899490220437428360258195120791746289179,11062411080211254139451559955780256204309569056,7009648574642826795737929070271673404124223660340215733579701815768134763941650167501618268035574987688648338,855669992021829442839103084712459667296434122740172840282812817777223479056315341541632208765891364658838,2268128621035718097731423149719,1812563058030099669030655336090,1822447234055403237280703487739,1901679023789758189140256268038,18580588891685641199430918284812040,1372167394649112762597458120581828032470793,299847400960540079474614099,222469359995307095705198428,3451263196546514905074481198579164874129130894685661871939087811125147,6032453256304777064266449613880064783705693665616800948128,28272909944781306594970668765833316301547820915098578924782044852033855406,670544266744570166231568545764309686233581110657064905,1897311299071433049011126223348969531872591917681776581167909710468815738721214423,28272909939837360760998553157774245512656472564086895678543910154653835241,28272909939837360760998553157952651474244717549219181424725097046701678577,2297839181240535336194228264946,573443560706675443987920282118981198556283324178568994304336517483702615244549918117212127934111726968830,309521759861241826231230463]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 301071137654315329141951739251738981990455500824910984462568415401788079616623748014535778399243002799622557575966927764850254857470011618803444619818103457665665201958656541738317128255091144970372747201189879187664099248546761513392937991704397771855014418937411403715894734358628162781883881960572575071588400684763348116554077516450291049115699756786586828191753645350708078008165036848332735437255465072224721030215301151246796779515553932093854638735233040827856145959682763312695746948404054928925707057415847989452054889332093323258608586975406621470878859917073006058686449749463438903935163430902324920228176176958750617490033892890019077706985653022139906462846569447503712211615241546552798574604688063841651738602915107261483191793324113989700710429337562989598998402177014039157597671060655161710090093323614987261758547606280497466498260265043379095966817014420298042637910193126924517200952209444428579215515731258014205961562519876055054722978821094436533306654943844911194725858888676471355725673099724013357957538281727860546959548322095110821797901395993428305006526160096305421933375838180941985028614606223152967270716936993337272143064134779921551043157793660413998199357053414810081410729097692053664275454893242287458385010785612258710404526513288304944888290571624022177859157583989091737933550746992593059129274726037344332826398428635182291412408109622000530762436091277583498389284950840575537194829217715077144537063782500781005235224524989722638552814732757929363804505415035341992049163738296413032892266990946693738636398651938804520936764378772702006013415120256567346485121567300288768780606732771802062358507199043688094310997547813715988659264301469588663186780980415618588341823022296233078002953133669293686816515914400698397805426975059455942396132931493784565972093399175590394343237374838167049692609146808632537646925965584888776152362848231888949038000807977819130964972925077662321670262933435498668187534711869456275617184393294897477926249852616123028241132462726063134992378573430645252593696892964636155091116765183201231188150087238558594302123391324910021018840282548567980118424573904091812851236883462636194528264931174246225694412699026885953280134002529798175002843042356243665414476764483755221696605068202374652041023190616604188976102045285982159534718881978319382070929491832737170180464895835329111258608534351550534999677679779723109259695257816731862162627455180448108986613655982841766922753410157844325381647994452174523374730412203685096364084328554263306184465080839460019760568695002686064506004267284529902522237856864267209810080375957921939850750881231118703269322116901158641079391521329738985372935463551849636564994809128658266940282726668445072834547463661961724336609929406310285187473371182383934046288396772644215160413074606757833347338200439744)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [70455412472758985807693058785398693900,421296776922181995248349635905208394098876586374347505541351645198,309521760131525973862293520,30911660040108546434440618560200721,2416680216823981986503558209554,151546921076557315087465407751392010267,229721881895267356502237212,163514354633383330987262670050824364062,24339485793635942417332289520443425,301049538378357577257623586,1897362867153666691946249626735504702473965964978451459006078033963558287812501539,3451282942601202759547352522941449807005566758400417970400679614128175,14929646209796445264594376769839312,232135009168210984311365844,2139382855178826843498389610710,231605383187430792115615994061153507308661349952078411048680621379736310849753,421287737822114271903230611440308018291252347737840795385916203317,36159672096968040816951,2069125490060475883376072430736828223791416,231605383187430792115051945904895073451930840640396657908463854255809384030522,116930836389634600241700757034519338538759086711104,301049538378344382580564291,2525695110135119783458046681412,1306803933613839324482243507922715771576705,24340010752750362510993420037792130,28272909918445801515822874609982653591396222230726686608033855546181722499,35421207755485221396870,2386991415660262021921964728738,28272909865789253947033216513410152768640859534345436920465557497805447594,231611678105880556100431882355325118893778239532194631410677312694374064628223]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 43019750105524065211296154010055482427410418471036462316884416720588801154409639039739246917380391097359929875105845381171554761690069227204115495037841334507013178702995523959166016656983253101084253207970846806000926149616975312285710623156531226862164364983606885483592072170331515401616820390462456221183796505748011976189094905673654564999395085926894760843473823918870435308216026218593177636494666672992886109844810655357854452331905951032231921439039544829280450368375976741271550576234308924835095620481014544748840737885608003626905415531243867240903089802209997322354677628024136105347301387919976935243202854389716496089645398068140360552845493176576309524389651643594356193086725171664990809284169446888775059377309295616006583472211021338309613405729826762060122675110104442662931002700753241272713683402497428873890697432649342894527483527317207479992396917008297498627860425284049082704415330369142275923255415583044163462491086380158309457422490999811122585801483274613975568202098173154319229324699184979060594995402348740350033303147393488445285507850058348536747524016927534255740303369996481917880906077830364386068881374042197625942663721897441386728868276782059860888211986783883598070626708101876760202653790960933268684806875875947106532728158512434096354215927039855554235383274403681743776240539894565725008539708515552712498112040341831016404291696277876049426662798906016283649769525599931908666771716551028941836584340997278301883635040164170247281187253326058866627933012831264499549492338535126105603659558963155730149682472010084486402981592939825612117286876406955964478627530302889178556650636383346469745248500168222420102630321011023899587699707405504243621896541808762014437252509984802189171559060850157387867657139983482999873243334885816714723610018913461741914454733911327343088111594142726019158316349205716611293313192054408567420071502324333442320711431584647562761505698800095942147337232686577783285615099526883667087799484590152109080320913838170910246731464962941288289552601306309153837495894433610266495960770690302358069076328263653910445883166325880570213611273232378570535571760200702632602141017148614205612260445438443669496211704627211067320228661425580549256983556233264755564975461161902047634021861476523252242799829243308083336041676917619875356218155996745072849810846573653136637490584051182174066382257011332243820667272124932395469152552706818729045789649441997266972665921383016924546354631822278020799392424069727732389340237826929961102037039242422276139919776994727621648412923806390401253774131531838496992693407524830172595434035070327301267591149199090404764751230050857112197258665661364803412195396056551730740827311675097923947056292710577979728062895430502542813242180561752935852454215200528154328113396154222241742600501244283191381098927373647197650750533614392236354673861877051333402724125985602123840430136420681814069469314861043015657377005509)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [15542774161993179537461293390789649863428397141957174081226303985053299612763249844782,290170533933161450995229399,1257898212318335824243342090976,1143500081296681268200734430683144867527111684697957099,301049538378357579942175468,2228543553112470649139099869934,51426725808363558581937330495975084477195004261294657091576635,609280568304287001528221676853103900412384942985473737953847644643709100520341504713673349062080864658240,2080014525801965721247528984259043729515329,12282968514462652888025881883331834524773925764503001679601061462568441908623075719643534291313478,2297839181092961383599183143788,29856974723800339592255804840256385,18824027328157957710540156440847234,19797929612346304102956218670293895,3451282952242904593867452549372822328163309358015176170650519071007643,28272141502371922865621903729532118115153483605214939099209962791467754396,696982703330749425451641064552421783806947,3451282952242904593867452549432712024741394527584730101558510276223979,3783299521305122776650426033133,24339961177118580614634365438305262,274495885712890942973317999975835542516,3451282952242904593867452549318375819903444865286736602871219856253942,2080014525801965701908995551081076813112312,24795162366590891303930,28272141502371922865678777700953331035346412450920250833522017294871864316,150915922849305364324665675211367508594874528179199]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 22078879411754455843057563034717389923399993205593628027143553579789587190673843049114774580322190549949051232410207825036642691877210148742687006518179868612244363698394700849765438748657071146230897278062059215804980313723670494341349437991361122204222779530593704424934906024457842994876804959728592623693414022244499452719846388535837126966588946549255058984105350253262447147328788057362464139306391708637590638681320523298649028608977485458832624543932619911977523438424931863993470187712972934859103132988924574687298563464814042128113352513600997648957712378732605835125716295049724385425228551148887190088206207292801670040555401008089299867817139225229114299177377780717099080671056142575127124649350819020390666891275038448816446699594747493802559873530650672976414945851005761435151977976274730861980022974410869668472434790848988087214622751372815155803271542802556117867543338387052874359952787680688464558316816023431443800847333443984172828020288828613701445279689483782607707447888147763316076920061278491081908530908074855891871227857676778403994594909772385727912059862648460851008837636164925533639111208888423382498613856987134685900133280204530374541123444768039376402923467712264071271977115769979813040928010524460209506009807636305845537857158763611318326208803939278781822399914093119033193724623155363190958635700093331135646654910491712965567662279877923719743923431828013375175898378181794446939842771055799527324992706515514963677457676693914713449349902949061876714897418525052861365075274404504649843747297027207299999157302862148720176101305692023907310853454292541026223187946548668259418234072725745147452445588941590790283860089595879077344422372235654623997067303247682413746102789563259293821959778114775647962230699900403081067252592494660373679045957435462211260752929924572385637746284432345433718851649932953311024184123653694667377727739406736883096031888355230476685678311556911587848453096633194255342047334124994897713017928687696046448285292367060044644186984957011810277224459943919764973624395729720692204663325934700139524592404360210750761680033227902831202748306408352190038340086832147595776303106306364676200559213700089446201136093999839815947934724597161555798214424860990397290645397964310365362756695857714461691797887708124977219296710219545066263893628436092391788516692266746243648340138029747739682176251185305069007771200150701350006579392065080594035225217276176616309712829579464268024945316202351468786529584394784442914187760100392580245317330914313662126158918956426378824429631096868044985346666435248950034654799070752754321598135504451627498882665299943377950395554818617139950657396163665163155061123329731603367055908374629190811701096266107699302254386933318359370178648776673655419438039685303085619987643125407044322569151840786222164214830560049217761349681070920960206474709312975126120945912290657084232098877832946033163110825619301266200429626580)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [5442013464301227563433993512403014267075601413,309522350517465499452089411,302266581756288502347179089,28272653800597968142066031681494126285748869780109834966360311638319866984,3451189148238760115432361295108901136941387926250094274418876325831785,222469359995293901565764793,6277676490278754709709146789059452500861540046290713748675,252572792570507286845427869371210310852,299849024472097779045115077,252573441607618231214372233678394139847,31288920815652421903560,291384920277302867188098251,696981372398872730349841765408486441133261,5709671416650001182430174320750046927195120846,2228553225847589487036609438927,3451289535869273543137799672454517166069968673060045409915655417144529,25475964284228668315058909844972754,2387025266911773189790659454163,301058836564314606005331156,100622078070478052458708024388254388426947999911854433743082255679906472828246144245438750447315920086,2416744297419774144186211935447,2535607095586795555852462761177,252571494337917327025512152811161134299,19798008898543603658876574001177821,15543196621292112286895742822991889454159303735401473321271196792202961170985920144606,761583210772377687846127751931758111459456572142002804144209357923763119085525278279691177710611490546911,5575817935492167824233863174035097044728980704,24339961226686310160317237124539617,24340010744287881575528233358894307,232139436386788674066752740,29856974723799011120373950611498213,3763492480381246631096749008102,301049243176385011509765352,297423793973223811311674602,280497946928776286155482347,170160981320802880477821166983538058479,276877220794718876200477936,297423793991242609478182129,2436495720228595432262971630839,203122855550841327644321019,270822702007711314342683900,308309292104712417071179006,309522645683385077314594048,31731822944967077963010,309522645467177119419147523,379619974628471217819821316,388082455365773622042764549,165507466282002041278224415580807243018,213349856354515998466567698872810677521,70000534785042973454043720994105376093462506881175669196794258887830439198943132717362535171762857247,304677643768475411528721779,421300392532781577976469725111274804013595121630648128179086468532,19472905956179158684737846124127671,28272990826266009135204096186922196271219952889931873781848998740552492542,1339493639012806636397650750930882969282047]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 68644457122987951081589666215958961411463400599336775505902614097427265037342824721490057827482631716578178958587988629700686189589481483181176214310956869194660711910731000882442607755074685402068452701709552714761720634914424207816570370720640445159828943710972909960625358047510945904704048228929957549669720979519145448038278318894085618042795399603447760364996470267902863312611963899788475400566187121340493975579665283021837372175043137378062963534110027626110713137151976416903895953164769017633507887340304127309265695448401076415989523052471081167511050456241703432567307495754080530713465936907516282511297053113408998521243768056377331508491406254809257255315737754258979059626932344785172470535167328032063687503322415955546632089635624660076100645090663033859734974581843147175247168222066803577760411448188913431004587167676974779061003874557611282089966352266923119693213043872374998615601214853694613060946823540706647278153532412597517325126414129725109216960938524107728423773429495905929422885142500818681665829767429016646225010252520040951368086129642661407789043773178497673086762909034945393624667825322677346782655535986556942542107857555143834529886634581890833099726318538156265573034440507539697885927303816305385364436827946186055738963495681889634617087842772238490578998124165461877664220627252284104947574629720948701601245478247359697163417264308629949308290910504035811177060702752491943575424940204151215832217335255446324273015339631362514242419846018677515443456076413371387423832242398535194445173844452180359759324512419869376951836045611201266484857617944223947557894075200340375541101718591395955814562828892697231568763833417461787724726568718119409530667126286225634313595752535227363983344871170401218379014985900122709100280011267270937497232066305589849959747134753459318639904733708987253554095886705548154672459099934107584168452236453633163900719209659279060466728628795848812343441220296580610060183008217985207272856253007812246565349714592823076654650121016531868940019739601687050935329751583517511041272704408483399249832903828277836931770098318304102276673637536530358122203243858983314341769199147365632053705499339973689128582921150504106079031558456115703050231347401399069272826470704587167108833545967560974061766217198204723159240653862446557850173457858771640780548402380005469326555952021823931090635201652469720107387793725446817265588914555610339759037870703594033032043332537937897140786991863006819640320170844526544864525127488275719304335944438693764225269708906767950777793106605643997251313998490142373220757619990421851694048518722846899807709864647732943108382940806184281357061289175737912280881995888010909177932406432653304704322339712685156892162428386840829491033499672386795154428666203874471740844981186980973498588864372905208084142205614314878683386771908581082889489650281407836948480655945489110473482805415796365072246490602145054534215679185164576864657150194522906005480708278771260935301793428464638275389350965347710818188)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [275663424097671534777640464,85080734143383199721626390246577939996,14273391711081279197699437545544275481420670518,502907834370965731076561290684706159448750644794271289,421300393734267062577646394494141574961153691901562072927848277757,231611678348533244359532148096291400245837590746954006455149649502131392521986,19797969280834093634738913020618501,421300392532781577976469725111274803756099966681830187112544511750,3525789855851890149130914539272,29856974723799896996555999982036746,29856974723799454148540266781779724,232137076788919857973077774,421300392532781577976469725111274803756095122124096543421709428502,90623806917643787137235718715243284687378394916734,28272950397867553809733385727655230287236600735307652609552520718154770305,421300392532781577976469725111274966312486032101143688553868732301,421300393341948204115978846754404736010674540895164857648846120896,57271559981286402266108475317904507658900157863457215218845635945191821702421080204311408141942002416880371148778,1548274671880827281838445373040188362856701454596811824133162931804407854222665710881763403765,15991871714022336530772059933452528231553907474619834291641270916729818835746035698532557486471739988915326444537537420274614912026454015]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 76568062109366028705795359585865282251931816631483240085242894703666662152604872218287683969679611720569550217646413645525701149281611809477623785317175670001224422549554467971592700105139067806925503498818584096292902724868644803094037407399470858001175250702892553318016402674812274551081648861384261126935996808280288311158221850060820566796106200311523971760881313272831434526457430400743284224305035005769581299134235364641738395250058852238981992664169913355977740072084181236903146292760636362866466753344517711520270604397440301190281574160783239217081498611847720156405161474168835420890082993100562477706660193442147679297371179349444010504047131346154972230902791850171077195539455521331559587421642144312930955219733506728633553622742945706936974905490905811875304830842812454246767448768562352772380377296124384981192593977033889612043306917537002684702912905076811907642223110074505646085307324868664820801388142852483838493834855820643032356619639647692673273468455735028369871270732564108299700782850809582275996879263284110500591040591366811668787649846581431533758736406447532031581733915251452809680868353718887546992275549731666374766730771069458090556736856371550552192898432814876729284601754276204490987053104887672986013956018494848811158728979172349560739011578133747359208549431456993532015787114981197349410099880890922969565019267823206133671236846220429465978460227670256877982109466645791709596932891852875729334324404263389021961220696825172693501877632682284362219404876185915507822027281312429535462641085576209619076396550495242161101522993155213411103592181252649625143725213400327534299430788736296650102062580695494704128384529357237314294729441574880839474902903737433448990322500954896787051804629158278094039926349822891781433636908157963759101394504613825475127919552533494262782839839498822969173655977777593999253363905973205040426374748895376449969464823831863967424976577022275190838417879621171086513716972909051268727387288106621742688364337638072069610208996516376233411824011242755646607142863238850288986131273069428939241868963451967574226650275023285555263612053262481843393366966002740421772680311446982939448734399472035640129871985719825889826455885305754928082532158730777555745288611410328715195914864809198469564499539149091050181651198392669885465050584340237174952808105454845159870748450013930907788472656418023250839211580335853009822805140772121892636648352107122533227736248168483836106022697263327876655931321131522397371977397995777236125782410947933569909739664927135041723862929917576396462517004123868490329268926040397114509781529580185343989366597900253257818517988531431009777357749492616517700296267645918412158295463950963068499935154124704845943121730382445496266652809056239810816955992485051605469454822139375986673526290236456823060004186854747169265118485330704511680564)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1742394604990721202857968245374876093262029,51428270572849313717830776991122412567882705337414128835668301,33945342142024709744975,231611346889465654870345569285833672030934062820200949043824092219235615811921,23071090406479604150217616649094680810351728460567532009324815063161037435378974763351,231605383187430792115051945906723288722997406854144690860779693369902480402778,3451278015931056282727606833860714078189101536445228097042760152295771,28558900509164714061609924083755357,2971186667128732985183248460127,2535592584787088871020418607456,279289906697023172663290210,211586961295182409473632611,3109856503562993133414639053157,253901431413351854534928743,37635411631660360903017,2535607091896960308352077572461,2535607091896960275367265741167,2535607091896852204368834636144,28272909954653530469890742396651781121125945602977180754216017727118027121,37783417923224175552883,691536856232048340511687632346929394362740,10973262587139491819096032550400008889999763829,18824057038719933631408865756588406,208698694095027766174269825507474254199,257527913670269359289575800,257528208872182545231227258,92816461081100220736602829895634927973297193429372,5709682289066254707347074467598609004345862528,309522645665315703492356481,2060145019929785963570591345026,85080734143383199721572292067951683971,1897365576944587310480795083734967518684119662806241373657239508455040908630567301,379621450331966111025310089,5709682307678611090512462526681676708467321232,231611678321574938978652891567407080272026733081941022721508457362263591266706,680636520592132038016979820284234238830996,421287737822114271903364415906847309712853470154287913190386018712,10571250205477618152391873309860064771913853337,3109858921119466405711731141018,276871021986040802896423325,11330118039870736900258375333520554983353330080,37339615071767034571169,51426725808363558581926436143321581761293819392270135407651257,212686865177167964631703080961911335354,421287737822114271903141245102043077284817626995332724245045422542,231612008904368568173949778881645631724839347259324008645750579954604447083007]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1976776011509995815635269232947902602454684201580370363119624376808914316201715551599423526560309799289096433860949124636566865811084872630559799466437027645316856956662750174010783000931517640104829123167291133175191911881478170154378916630651187746462905914028878559094857865697541721910564181541133013287209378399638922444303540956350124831435833381213895712139126829809206996188594591322166902991344814713000345369898623893844878970830642255700968067969689944803166556303536682642123569021419219795423180190044762238507324774534743429802217115056815360795168797834236601392885136582449580931609568858231229024751757757489649819680207108033499372630419025523486798604071294989214720480381987511761177151570650081397520766153937856964319260112029794926041582502296649541692867269807415549664748160519978954260074468995185572379287134180838633595551796993343240130521442092439425978344437272098482238490427723575952702599733280742844881545510420210487718937569991932492425352263685550755500386394683717145218733329541246355535218998662959224329148515410424281159851351268182475651238365201489200436168380329310166583358801279485306578285036603665767594937641233113503076987210198846287116992352199745600807863746467932291901402762586066733775486776160646414571877435143824141332388524019155035822351254970898019855343858081289781699442948031829699943180555108789244928886208218226179842542140328577004331149548561003401918816942098470992115137984712499410653244695836942069583022809454401930542138688988484005291859116460598972797463475479457216149491663304843494462150608349117629946695920445549881818355054866520998192841836597244285366485304498995533467586215401867129374876954461264606002217968984486962703342302497710991884651447010540441332347445986283759544809024634908088949518719041029809320934447877048906674819066403595747650763604984614054457100580866211457964431778847735716764624449324682658625806527037431008932558309538258193510647646974448067982418709016114008343253577103126006725895109601065922334372095669831291958118159687463354881033609290265910347210889844944024393240132051991813661079320574648090590386058551529329153702660998827420957727522738279840636062268334816020782660638777403396170453939275734374513269191432566312148474910591282586633225291643461471222128501244334753667650786143641086869009182700736159550109110451798627780539977717802315215880986949771025567115930664938950971929982094402183791598145219347838058905048497569991090380787097001101367740513554636292452501423515335065658615160396128217401571271745868467632882470248247544231665214692033245964620290407469233229569142618703058947740328924577213569372674614697461514841006811139672773630211701827042406609716052454450189618854516484136359736447336485722549641936771560865312388971382548874563681918880774441760766765324136438064795866638976431913017496625231437159110464435169822374610047519054884107547046584059036221)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [25962722369331634563323470496049755,691536855745240747478851691696985163213536,304684285785520988619189047,290170534095339431124183864,33650104151658129173305,275659882268902548737272634,217631442927400348351376187,34535655966782994688828,275661653156333624854227773,34535655960183509003070,290170534095326230542199615,232139881090491989481663296,304677644146914154834733889,167502525477800362327216208232658152259,646734717753042338125484815166559993584616352945703658498862230344,659898754211611986462724568627018797624478239870772297405651102537,666480772440896810631344445357248199644409183333306616859045538634,673062790670181634799964322087477601664340126795840936312439974731,653316735982327162294104691896789395604547296408237977952256666444,37192960029468032150349,37192905966481294404430,160191284663678515975019053803954940754,79750578122842671178479576647557299268133214893596934634875731,34978377824552023927636,151546921036939606610116493107076180821,28272141502371922865606926990343636895987651445360920154841779083961051992,1897311299071433049006505540852908846601615412393496376675738636623576789820025689,12282968514462652888025881883331834524773925770490043181528595664051083108916765654960784966724442,217631442927400352914778971,10973262587139491819096032550291913697477962588,304684285785520993182591837,25962722349988821413458407658072987,766317930942230799524879776257951774735058576583601098,275668146175924032565717964,485475271135564145994297835275939644096308238113612831890698546125,2466273990020272877568820816846,696969406425897053925368457537443566365648,19797454239743702809986264134233042,24339485793635942417332294083849172,1230518942219726694091967347935001846194002630444550500792965936449578840337259937998738140129,3109777922941762106782305299426,28272141502371922865606926990343702235518687730131910187654831277349153763,231605383187430792115051945904895787141111408069157372036416233409903262313444,671417286112860428757809352904920251575337888078974046558794197989,645089213195721132083329845984002643495614114228836768745216453606,653316735982327162294104691896789396020527793557004668061959498727,640152699523757513956864938436330591980665906631936029155170626536,659898754211611986462724568627018798040458737019538987515353934826,671417286112860428757809352904920251614956805629680484230970649579,651671231425005956251949722714232045555163975242077525870787341292,659898754211611986462724568627018798080077654570245425187530386413,640152699523757513956864938436330592020284824182642466827347078126,646734717753042338125484815166559994040215767645176786280741514223,28272141502371922865606926990343724016248951180317062016164104187095952368,28272141502371922865606926990343724016247653096190444481020789453142535153,81960117933698782807349774524526397917929785972827844026739699,2608795791721446681294322202221626084217904888303946336966024258466826054397864949,28272141502371922865606926990343724024225455227476444609172556225717906422,231605383187430792115051945904895608713361114436066927242153258893133130017783,231605383187430792115051945906723288695764181972335231857962189884161415261176,7009594804907775093785250256334765343036298377902139591127324337487589881903600984656831923962349836078722041,231605383187430792115051945904896054864408607549719400569519763862692216351738,3451189148238760115430533079875942870643207026421531430256327524789243,183030493772963477492718128611621775102226820059165383571402154305104369581452901892926461,9078987960581287764433349324064014858191981062076594501013381137913149757904141486830884426918911]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 9462017053167379658543892941526372420478730100018271578038866862568945819763812517805852058571741137402746088360923503313376320985695817084126419981499161379327543110802488813233675796807000408837875600721439593332609028979453550174960797879829232698226895014207054457520865344485577239913333340052583112208455329826801496404092780716450225016572600407473322964580576560921084042187403491264644635723437916939617374118735601219018794157758439101351314695040899210854267288627932622568752567714150789572536002022659116025532065699656480527928619759830336426581537209841163376550662643262137172859859130585620788391073785945832160970538396667653980034902772340177302580777082799927436896277976680964223771296514051857014698506005083199772530291081385386311264032178846229581236718729952658713696661747034219239478999961811942658199833217167559886462121855214804912710582888754808697154906447782009595465529711147208442192795090378074849807333704292784674208036647621030848524940325988258922978377897235342520292497368170859047887222515242916567640030809793201300080712240063326743893119004262545841272336917173170623415577973825353497532175162671749585634602953689929421646118961008474879476615786746149037233242104709765713221854699002515314380111289641349189231066201125303473466312874292417111727689366694382477977791977571850907171299765886921557287927579712105126886927417395460089002145203159500569722505469687634695353236759905027923096951241615422461901245189052188142665919331572070294938207349533545600002865627736471167248851648170574014700520579904604540353719737806327294097589708481390510938717035241125526599163131119707359559958816010275509471895966159115891514070088749267481578631873989508288730908505317820140953442846731844047385330145136343095220642362990557505925802368823796313851617112172667274600035258390489154448079442447181778193138120046478855164115394211721922941865659185991008174453685773124364600762102404328281306598530091324086617476438610137231271963134228087233635908426075411139821697630291634835436169960461335077925120111353195613379943079421759611257170658188131004230389193306153967739631817542686641526061281899824482690156669620365070292628544780840994081226568098018584675306272981367623402111591610352612307712156532178669340614888909690022096178806527358007227622899004821794172914370394494456924497576025211484482851820874232688579921343264206870644959065152131541064566914813682223204674748250202971287788773885507676744624278971087846835801101330526861076265831115159551536133222433273879482471460170023170299112555487477645318477066460626872946035895221983695776485245846587185950829088171878066371565947990195657243431633396010598133994104364883615958704213542962674168592554377925959508915791835043964349899171463486424004998948229362124496403019217248278743698064415841826659767983906120540735287505429348167223279836025429405489178407780609973801125373589730992117497237247803811120660458606710047403662769538621173924898579437885480418267327128612026607283442320735447255958232917555059066101335220556676622287284463372287495875186041917342653860434774519680522826528328457011759982212)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [3451189148238760115430533079875932238117324873712083343134368028830720,231605383187430792115051945904896099438673756395690475668424802279589890403329,1499385804988116807620346909586405581637442110655522849307689900396838970256487994489044249602,25962752079892577412450065121815555,25680894312502955256837,28337333772007582903303,252573766324363188656331305122440588296,231605383187430792115051945904895608767823574892452047555332221007673615199241,287758586387105632583101450,554586462543054799764806540943348365305583144470223186151340125195,37192959930487829146637,29856974723800044138097054733085710,24015492190628864552934718363151375,231605383187430792115051945904895787173789816165668405776311243577487933713424,24339961217017412576773608484187153,208713946784002256839533280177427557399,485475271135564145994297835275939644512288735262379522000401378328,696970071039894946382862043457019874257945,651671231425005956251949722714232045624511589098666835474927496219,3109834742898240070094595468317,85080896402679372780652826090961939487,256320168063874101302406177,162184639830034396645680959728705973283,1257883702847407281449993219109,1897311299071433049006505540852906288527697065058739043827746344729929560697482286,83085188219282875150287780710198848559,1897311299071433049006505540867877180594134303357316470879455936989865790416071742,28272411106775710719372716641027329413084952573963829290333762045099814062,301057655846588688633408688,2466273989577551046188070644913,299841939787461970433420466,24340129601038763005572956227251379,2099763938070932324591596907700,295012731564574978445978805,77103905656923706592079835640368344248,28272141502371922865606926990343724006943057125696033370694144431642258618,2535592586705766480248910163157,2436557382677474330521583987932,297422908529495077502528734,1742394605801769922833408628691779261050082,2139382857244862179753859853539,421299188530733868334939738018583174728741508453202621653516201225,1206052624395950811197690730453809220154195398388060069298937989979295652333020491511577586957,3783299521305050683868794793230,297431321127621364546645264,19797889998264751588655474400472337,36749175161640532421907,24339961177118580614623372737948948,26043643975789873487771007501741334,309521760167592153471823128,37192095100820371057946,2535573241531181136991503691036,421295371390864625918057417369458694431303801173537416217823194397,421295371390864625918057417369458694292654516773574825429121281310,421295371390864625918057417369459181308169491956458012943783996703,421295371390864625918057417369458694332268598030706994225893256480,421295371390864625918057417369458694470917882430669585014595169569,421298987393824974205927581640920620863738751113503526980836306211,34683500108955326229796,34093276356190658506021,30256281531265033841958,34093528557769791253799,32322316867520503622952,36749337333016076430633,421297581347601070650452414026925468596877718691155260131526487339,33797732176031713471788,31879811257309774589229,302267762221753456221334830,276876482852898336198143279,301058836402119036642307376,280504588657459513487666481,276871169560024179972156722,299847400672267914899500339,3644649025913053013596536548660,28272963877840284930406257862934775963668786553001562752426332771176590645,33507798548936882687168209103531318,2337507670063300966395765468471,3486192698523052831414101716280,18337199978859968013561975852248377,20122259991862400286769258042109242,28272909951364128293292589302617368384550622815456269065925020961861971259,253908023169185268706937721962045549884,22342589571894955748622818434011320335234369478384486878673774281557561438091645201725,156867727846904408840717657774124084543,301058836456188620181384512,3451282950837741117332105015977494542116756405649438200079795782856002,301057655846588686485728579,5709671416649757436984572113890676923577052484,28272667269052769816137486354006274633725332696605848726277788571308305740,2387036148129485328607315799373,231612120100754164279070456526421578860355028415605024264334540687403407289686,23193426248635633365767441580374347764390813927461050899621631788872131497904793660774,109625290238385477457649492281969434623558860057998,3451241804987269729395932336551474085950419203753176400755093864361359,25962128096456822802569694965968272,3451189148238760115432361384371772956869961446878394199727373835349426,231610021551931267366933194898918849884967033703463099996963253448776724426164,3451269778564744189898648971027577560909003910262892171612770790714807,231610021605867615746807686548674429832501631594829036536813483331061347167672,231609579597499221680421931100633957095428287420420118153713868779285139336655,28272545906509046472571683034014588695134752336035307680372301574100659681,28272653759460354209035880261307856090750523366750502703698283247246421477,48253890398671033208544333462577004057868216937429253880923432109525955732972957885200341829470165030500331466239]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1080097905942452165177132334009694827836217422765762055893802424547416376668776010489477750007389172854596787954381001459685328350848984870714352204598550481523120217179413230082126398064459826532611911473194881671623910035408725328947727379728934504258600231710227181238805631999831377435063662537453348379483487485306178096932618586920042479545534441844965481625099291338425883728618582849555800466231520856457786203562091635712160842172001375592083990502496076648832580332087410376228847935087350775740980696890420186019606458960458195750920376540267407948979420665452241892351286544467838027545098123327636842462294479979663983793108599297189510459338576632907108491570811328397722269630504780758669246592569470936937331265951895691746986498568282908029522030950942303017570057714410017423427668261554685750425742458761455456845600689959696492757926160698754901039929390547300167465767903547987754366646444493878032448951367090270801379462164714140794601674123289372170052065813475981243923423912287938314189713979592893807669575581913905032485101373752383754900561393054152639653563750593351030801349923569958239846286141088223258438822306405807790035158886038054307480832179276551396113425872788649822332525734820327384447967419653387200211447135126858023875264026469353622912213867638498385160991100359901434707316719429391315062347800917486501992969789936405055832148239869719702744001856318284272135971604217258560327048038514468370232809862476772001491106161882613649675064896710002498916653465181557189354169351102027311482341997284737920662603242961224519930236583531662138871586861787232014437056287583252092918721965472700360924752700223950295084547600526635876920415221399894814067359136623566850063261743574000581940247535326508082123069854744853043221269919810863891181226584490211416180062674530900930114496988440520051643717970899070922219316928363110750246203069955358147100376549834713787800541436385813194401794498890359006085011248102071346214384809885435164244674170474794917834392437473026388045865544653812841641791164602686693264108601687869476987974088092595954399014479583420586972737698526951026073441716258103006091807595539408135568453790693925814446278281519720540808968179528413483435747068451389645628860504598883410065825037777549509256063227336528353284355032643020980529732742447879786196855378168973727304225599355532488459014877506558925508955032926114446323691564410563810122708097864769662651247693006802892063679892716694320344737895063240316534261964795588239983770425942305116638033234654779408221110918801287705017983393844737164465119432901015192111822943826422597446273664146639419269778720557320547611125109753737930383782951567617468522350159710736358677481703652108137465123421791492293524331607699082556438572070184780268031662441321890101562163317643065449726320663423141888804355307100987633230121137327423125425503738450162260081315075577326537689204625901404848625244586205743842939829304191764080237895005887556608706313358772307145074514565465196004366411400574691873994172154950116840189185451514123559151153955832096372408105866192767534831534450080772453998622053497973330003559575498443295033253542098633898692579863848782522527074)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [10304583255039596334212659381972538,83085918029501875296233543432043671130,2773053392567967126222205529691,13381971624003563297959823989270695592199368287,83085918386032233683047832667863658087,28272909926673324302428905186757449495820046047064808335826985843351268974,5174360963117194438887455758878790776087785075,28272141502371922865606926990343675014257994163179097331347672011572752011,231610794493575883489702998185450525244726401910316983334203723952574814400142,34387865826016434925200,301055737060904061247467154,301056622792790606660218515,231611346633296791373939897979729350686490149792369684709844590768530639990666,2080014540567569833150925644613477519568780,421299187329248383733762965181902059580289606982945328422291156927,24339961197672090489566135589187520,51426725808363558581953664051128821986432308368443348778135489,51426725808363558581953664051128821986432308368443348778135490,28272141502371922865606926990343724024225860776628477025566693792446132164,28272653759460354233564789478329430361313469748226741217728866591805190087,309521759861331986184187848,3801447146244124618,13203641920893782702312004390577990345501224911,3783299521305122719464814522321,20771653708129330714983746105257940,135287463077623959845801432789325935515637498989577502316725805839606314412024739584552921,309521760131561158234910682,80936821547430945139355504344085273825886748956301997428464979020039968358059620143685747221255565277,3451189148238760115439303963207562171199613184786175069167687904440286,51426725808363558582057113214635371124020872818991322352758752,231610242556107237178664869816654062272268988293900415097199202240423194439652,280504588423245939216592870,51427657640486404531012868331232750760891714300864756427698153,28272882951921334642521540595201982449376950153960778860827870246888452083,164844312885051707991718555594561564664,24795018251400669212666,37192960009647294951420,1897311299071433049006908010985783568726439412671970522423717826067580682436521982,2535592586853394491436137197567]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 19848053738795665283218967177874598568011080723460804667252212003154349849574801352837796229942234512346114405629304836511524916882189141141732338854387490456291371124382839724805280505064844422484508151961601934585491488109422479264195493107656278831198515957459176408351220172119986323826182482949459771380992673408160635448700959877581011432953805238891397377733608599710153459871040695783860297596605880254372056835995046437061005865829081996883383285903762936710629510276304267208987025461229010525930999092082846932003402659511614747621940205089922416128956755288895920266842225127530594453721086666251118628600725567039530619847527454255229317557989905105633633703750654858866321818605560466333355684517167478826286618854797079327672416419312892889754159418120320897496447279663421779362204933993261617611829742474278175417280190197022207137872690582367866582845818828299068489376471726392000182038942444974816751835489190076928422298720318884556098041892084813394642433614519705652365767977885042331587090523574596069376219391241316306879391763670284429389389823696067075186473073414752395161252449625113215593787790916641808175588842954426147737112940637461004475028289046475738400252848916863840012151826296740761340266533188439100953314605682093825468456985573617396825618088440679769473356885906635224331087862644789363100945597881281082154028023854097022975249862631363871385359290863717312066576877558714557743768589687917957593148381674588995820824858037549394531551622141618652397745135149482192216457313496530902810444900168048212891914331647981492507924799306629782423766098938888750056574181404236231096714109447895154226583958048571991842157190654989371915904180666952192263574546665625385509062870316726524411487454720796435129806610891815412571372381611499179575101540763754998765576855519572042324974847451521211003965634829702627599955085937767190139906647170505720053585089482682757638694384269319307207301335784672287183415829674705175051063166161837894533381174477667279162665084106909671423898047031628751849895009799285432360193679586002036041384784945156670468105933328095111170695267937602128413151214983098978988055569605809023013696938414207008633837694826832769698116193010120145402970183099969818035584912265558074970798727192098957091131528469712276106308649409224077335114938219301615938777186595124396838036390208777146313513812249674986209120222273722505685485617760515035024872680608182078186777712941049977983658190783474261310288207225048549272431231476604379483702146355474054192725572106178360900815405904337365306588079088391748997501318184260062066797145467603279187872642378054519732332165252887403723466730907421034096935624075183052551943663189515804713845813046143160617403767305268357391444853806385223929292876449436676207181364747347723254498286135238997014929587441470160077501541468931361441842815927896136529376859201334232872730218946149215641806256753242837413)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [309520579377813059704205312,149212513697097985826152135737436919044442428371061957291420073061971822218745254504902658,421295169984137736258074213727828555186887702906418003406619062276,1306842482686674560739539740471879649374222,231605383187430792115101075559422568652264248089137551432718433253271887327271,51428123617904954418597552092606840189180805997984445227249729,3763488851832612072969928618053,189993019082700490482893480085677266869622074727719297410661463246116703146599629725282422,421287737822114271904211909571235616601509235682772028987928916088,6277841117842580806901272556677743098875495716759061049466,28272586346429047198531373938321761007731865985602916609808446141642846333,4129915476241084129444900548746,1812561847628342134795824017555,109625200910156179237421476558472503722410695110804,231605383187430792115051945904895073353918219880026430281960236249993510531222,421299991999890700417128437278419609155761758825904188228873138338,24339961197672090489566136931365027,2931576218994883743416842465449,24015472386006087626070777938882730,59678485979069533058490613599176959377001473777586587062724314604888896818320000053127330515216700963219548188959,51428074413420082884056892499734353088689654130443811942740453,1393964742534377844685949664404189463851494,309521760077504773130826215,301056327482821820817912296,6277841114919443711432726135221478648521596221026741957098,20203548144637706665039233495871983,74375069373081909366237997662732409729828044525074106152039204454171852480039861209784922414294544880,51427755732175102862551890874285278215123972680209631502840305,3451282950234845111591137411988453954859865070339273517244394337907186,2416730997464690779610332049907,421292157171473160444461150846037107166057554766819073072100192756,25962742176372263093376872839819765,104451936697751779747411304178966202093631384807965173556788966376298906936726575188988688426435785207,3451269786198582701378242521788326442625013894262287679063459999691256,3451289533659439436262774825372761973116160127658249644132413140808185,421299992245033111888703103863241778002703657693051027335373304314,127329684211038553030994177254431239508898129352736742828350089440002741223431614776488447]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 689445612146708719048569376326167671008952621983737423702148565260117230055123377052428809094701855935640209975832856398667711327986543902129514110894590658423226890184244069531915227329456342402470865185414635338881543110002023632972914501157705304820578807166202093456955711905131039023091526798948417297112808157710745592595438340322802192755558038511074251596853747802980201974373878568574619946603211668459732561466286800712790295724566235601940166012983061479131130446878406309374321234985666307824570464226928201932244013519667508785770686610000594748544077475492987478573521148473277563184124925075462328576813561857985047256450212374116189008673618377982293249188717608897119033910937759772624460139267805792887199959416633379406861678233184148869820901027731929540110535993134987279583880778163236685373747893843648000903554799518279959097607327150673970435601525702441888024170022758609623783052210605573581411058531109128812377703288388290472689321824023640979499606537725531701796523496690548829983007018618854970772253828049158631464818107136339204092614571858006913991956348696122024681508104153965929212830347850697549176301094937016547671920239635337687247668241249655705495124811431874669435002330035575862598889516071440981297912893747728720765578428987536214467364359660906103196263492646894250037801968316456513836051265588607548874785960947310535431049142723510215807244562219043496789343569859137864172224324315807494446176576365523004802771825335200673811027509925745127821041156640499118834200693455153226872351331164456780865911002051246186639621781897908868726983988634344026322505647266597518153485626289520490357330732406670646516469893096873738633286492515047183893948520414976268568907380984627428016097761250547734587671497944871683964103778268197824841929850922322488403148419698318290541428041195758511253314283092330158442301305675135732296261540361373591007654221205425079733398450806099075734299884008188541425392146892533166901686005091902877099309727844305098074312737183138710277836477861139265019976081181448578915732052685476749101839152039988235475979495857633310116889048783096890197337084114253622532202055239471525719225116677515632893750491998154117130699609865484592155081267716474623268977059666317220975706799852104185231022648921220043331327264984785857483535541486160544483842710539418669297332493847620730654706970737563599340938753803927531673927859669647610177440584385872254113897803114887469246721915864435291263105854793925523342375722351308270425868062766195776311100273106867495901538383775026720436937546909490069423219387302715102059545744633864426036254578130240089458005356900486563096925159771177742384704624436076701528162697340850430434416858488568637937579338047526765110890145370496314422534447691996701941001763621284480833496347650080648008523411236629221081071347742922906149803254325578860822687681921065375614829474348498842328075124538100438747854785633663264321964245)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [421299187329248383733763068639705710440534140448898351459242258966,29856974723799011426673701659521560,189993019082700490482893480085677266869622074950764867003156728270405458668117897122329113,24339654167988837840328397263385115,3451289536271081611001199457300843325004230740459327365662492321034799,421299188530856596839076014209764595784626053217627255777130885680,51426725808363558581937330498003345244600799869762783610155569,421295371047561678425012234764904390670871326155402982487460590130,421299991901787040558885520830073550245842747493310841610338480691,84416120086082913803342902408424960565,15543100273229708497855277387884334692363176742554102598761678896787285993939061355063,28272909951365736212241750232299021011188763594830507872080172789228024377,25962128094038380723412692691300922,2535592584787124941598073860668,305886126668135461525664317,3451258267465642554905456814843485259526035263266291097685565245927998,2971186667128732985179490136639,3109849254287756101743765598785,8544962709956185333785971012004458630506836133645865752714270328229053335284605258709723350184543,69998431924256256597376539392455671763938097263193059297531395030667647127384831521438336761549795941,3451282950235041280007872698349518059520247974398950974242986248286822,28272909951363928357902110695049646960585037630803357419202242041181811303,3109815400085126236027799712360,305886126668135461525664361,3451189148238760115430533079875932237549417404809836571263844993118827,3644650234838872560057064108655,142174744228918747125997943929241083079537609958425319796271242972815412301399754173124918539221156933620217862691263431108115429002511463062,421299188261089490795652106779146091110651981559670329761265529496,3451282950235139347741828309395569581981526667356118003418768575214233,28272802026002384403649739313548983379032369444290470380662883633461637788,3451189148238760115438208059992460497512395879519754696201047998116513,1897311299071433050657233897501955117198922528215746349639719665736235629560640165,3451269786801307067612421630445767817839003723764904581529713885229734,231605383187430792316556881230564883974556351549635488621737802957887114752680,2327229241294397725437029374837633298847079629284653671698322420827865630718735020,231611346633296791373964426888580060116671844991107736934139445942346359157421,272037975092747905303884464,2387020429880040892399905583794,1897341152050763814096024429156664181385111660659638633121956569263913115623797431,515094353167345854753087280561971953185997483695017269430973510329,28272909933262775502978649463375465409705956417377460015781388173627011774,70159126455017872998844341213748784133522611548864,421295169984137736258074213722509209057027901861901908501178266435,231611678119342428883876668986561367664941647358378178761099140197090080502601,231609469439191695901286810788318406589118254904728567207364971219584072201037,15543204036512375725962951342523977307729299783975467008398903750187782183991364727637,1214273717129994324114192193301657101284182,20771653708129330769009348373001049,421287737822114271903230611423027892037245548124575387627078038396,421299187329248383733762948848346905842780377500275685780010480564,855683113589991686485401659201533858175997325042635734927212679179141176034832038797592091526668890715065,15542774161993179537464590425971013078215241671513912914917744734065473893641466262526,1742410558484840633785678196922242550772735]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 39535057875480140343946117440681195237374509186241968735086241897033307554282333118943373953610893579579231992570437815343320069162226049809494195737616144453016826303257809928124227746262504231580551825333503087144109725047748475761994114758056495883893867862395788764273365846770867634387804931887641531246764580682302448757335657831760137034124621379201186040816356089672041813430992828816445104245464186117647717144772625996455932422660372027872861958301343389494317830977999439569535585057760566448845094652140851788240560806633601288326543560303523647743977961538100939679176774307846077580466273435283407663596242214450225037627664308684046857126692736313871828204409541900176381351724041074549534412058573845842590180878958950251348782374269361423484749675245678980284709672902227339336133332197856506465903612050043661933774222570441185082982304858278572142506461111445712442620794648347028645619243029381196549716826174066076693470957104191856603385818903736701315181377402186341181554942043312091676244418849031664761017039351350031313359712342669041609585764330635301813587601487952766115532621529615122329022879198139515985125700641504209410628807304416609161574071568220118764026528981399709578071963131521774732691403918593447006130205083577582749798026815400105987397785594350487206013511997129600675891210072756264935486836771525474138866586521209977103973828538340622477154309516750551487536984202450953948882197727144926737374029534278548906288264182317698419809518712657201809432007128995625181564445725720938212089733656483674567447047987797534193950632385513689838559675297094251325443424890402605666149932740600931660409823302407132448209891866133115894690289941624989709450792300554296411653161921857549761814660375059007902681635597467073836633795254671741513329545240393061411267914985420750318735457888694069191294290247654754584160627880214310759481958846001410530711998633868855178154780479220166726489592017246908798391700723135808746688335406399853005910567857407159824140676789975961328937586424757500302058009205412505359482794515302661745437578307134079136500106859991750011863393449088223865769916156305281972871320729260203997008116803179248252567589472381050274443734612417623885469957056851377268341347794837960404129126401104743654512401525965841864013514405750227339164664627762153637210782475175324138087267079011300234277209184821533961139947088219903044301420112115117473362014025107041764320052115263786003804806408686076688925386309739807089532498055049380234189526986044803039449598685891022531816329399202380175754196891791353449152297909576744771802070953769316565482414030402810250444217331135726505731090736514509460203074835011592863272271223293449949348987390663128802963321888341876950829839357671640743145158709846222210020868587973789160552307954822563119182815582300362543495145263165695337594690863315015203161102859136184403421162261164414003003277967418488701375264382119881319334841116157104400080216295255070228)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [51426725808363558581937330495975084477202825698800706497459280,167502200899823163720375942702526018641,51427608534775659653843950230576145108522306417689217914385490,1897363773988327114987118076241403108227836710531176539762543232603092885219750996,421299188334685194986829225583190251723236865923931626738237748310,25317301313115603388468244478859374546156922127122501836924692933730695175827184170083,1222348912206626699887838322970396451047382211767616758688012531335062587489609104729135723627,28272963861383632419185857411608635266325989253172587600912107123961672812,231611678119307872685497591289917026269761140612251101192510224618903246910573,3451282942601202759546987058209355562335141161452735210165792744584307,4817527259872215459177427962882503084426278008,421299188261089483122634689985165023193520914407355459772383409273,277154422952948692408208216586257216636,2535607094258197599580035003518,270825949229279778015163519,28272909954657347928665737272250884843993597393539186501447043928112411776,217631441774236927832274050,304684727750620068489147527,304677643984659205938885770,231611678348552993829870688748916218360898000007873512517203472797103864329355,421297581396596030627862052156744869489796080712500907059650671757,304685909207006681149224078,421300192425709685482457829440279063669340940396996124820031059087,421297581494720652073472207886935038501938964188820167421085529233,231610794790201124242658813844516314566846221353097259022969009385411823711382,51427755753133401717286371447055669637483650252830618152252568,3451282953449015436259808860479494432413664702662953986628930458006697,421299187844175866027021534923879462878833129634928960329508893868,85080734143383199721572292067683251373,297423793991242603572081838,421299188261113437499979773623460858486636037856947392215982191791,28272438079887017028446432142208734204267837262156117073103930395907765424,6277676490278754709722439069066827732497185804470845879474,28272909954657347756912483638065320374059483989729067487739555529910301876,28272963882775191713437318804588139171136437637424479109760017390588310714,51426725808363558581953664051696897815179897952031258095039675,1897362868368522343501817483668692790058835609180902234283111378856342124416644320,87698662640774493868766943725793512193935560062183,231609579934539693236413294055613825124672480922331107505212074594629955532013,1897345678823412162722241999133081003084555374283762356408805038735371551383139566,51427902773919505904504755033205357982392671050987224257967356,290170091013083725710374142,28272424586749044294692613975426968084997060967317096114323530632977102079,28272909926677542588363851194603992080494001443565895133399419416867157273,24015403015424706445376279420253508,1897362867153814983175669142437763674032883830908132529154864999050481544151348551,51427902773919505904504755033205357982392671050976227531076994,149212513697097985826152135737436919038450271033497276816813841773307828815712815820944775,290170533194483138022978956,421297379523948592369702953232018292591800656244510540243523778047]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 225143086855228701535512121841603221943285507908236682656496188573273851282130415958386073614748866398599897346727663043700937384670379641961022436307489479623114374148997615602666556796910137665412718958641031720883018521593970296392363080786399875969482415559604215720245196117359844609077889410760881776340184607805307459533645148684688388709522403204111842147657151934555153423489642776342691932064583954440741566258766699892761514748194669460688557572692446915813279923855502767968850959032322701524842012859871459168776354359632301588889188617875744123574594461930967247931927199879768845529185583382935088818811239277845406802383313366587911730098237908410302090856195439182382081152607788192818431719693243584632304663288473549054925389974445236970568190545878218460927781058572017073787705876034064696309885713471498425225683718620633488961242267395960124824385661351992764734873145749054227955303402934499645449912968956051639781627088913069130326542194768754852488012387385834700776682740453039379143218872423625349206884913329567024050672103847604160822377608749060243948361928883062460609340020267211199769597735041795205818549385699790951116613102134358699289157193113498339413936189389625730290855988669840562653255935047427451749154387261666918876995383494595175731334166002340988832317154143403642976039684623549826960990886725840736949030825472340222102886267483265619682530869572132146263732037399554199434116644610912519931637149890661383178525867222601474802065336824653403392866251128878163717206596470261727015984648840924912695297188984432986355790987070334075175498847137933906364595652132721769361791039408137452656425743401795417202980651802120351571449865203287639845309735354857947187585686913167079319214781281371962755211568895147784727707068877270482197428969425406324614462946932084464111684996716804808875712111175561922398045182917183664668337855447438966895694996344172761813960768938347830355046209625343617417462496528162134957336739105584474954319310498258246593717176595009540570142729757316564078439113399240073816082546908668799887311906987076085702788840865210693883756772589191433155721872224378742478172525853533618879460754608758427827703987601615719903837908232618963283678904626372136555517917970513929550362791086245365309918178783919945767882282283623823460314093510331470358552468686243984665058601503523524834677613393537469224140186579224934753465636204820098855909124721439750938703201787646618211117814567409918020086436397454972453474313140842152903804511488567270186771919946827301694507189290737546237189913276231158496388858265859743359934350171206168112277802891990406707625167913402880169653895279599406712131859367910101341441633636025427813127030872702207460851829841983817162121269622119247067019026542711555856066730488717796159426429466364633759004760004436515689895164804884445560656533063961819560797387297518850412000555673483740222728384136376536891088282266999851309812056321386086492351545248432363721238423387341525144131141912853555719017389945669674301476444173894799591980)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [6277820162831970935608490604639325925585042852902371505677,421287737822114271903676680792117335628270039051164557786322744849,2228553225847373309856448689682,231611346673723546735531955653633011167199336338824841005568140062943744538133,28272653759460354233564789478329430361312739541866928500461435693986919958,231611125993140993674645764574822548885239664016071552656877714800449882076696,3451251685447584909580038163651420797543104711246924172224164158420507,421299187329248383733763035960634946993432844378891410635515934240,421295974360406206508137993285608178945822361341017703127100864033,301056770294751575146149414,20203548137384151747351458447636008,28272909926680355416571144656502579763581729757057570256233084185958856234,28272640312401330066075050145058399241835724267669505957186548535647450669,217629966953473944232965679,1043088755285608679860697858189021986353612569981223857509678785091379991600522801750413325890,485475271135564145994297835275939644551907652813085959672577832873,51428123599955156684308735176958733994967597021325195717556140,231610794790201124242560668279386866049941830194424271665119002131759571056559,25962128094038380723412692422670256,3451222058932581874923427324344156422495721749750706117383750526875569,15543241085457471937942909207828190845166567219681442447059617773094388359010182412232,25680714168521618995146,304685908990877877084534731,127326405935048126770882915456344009521903059011740850947186826809113717834256333322467277,104176360498250446835813340507320523145647502912388274076825891024141748139982013001939980954297186266,3763492480381408793662777604060,228510151756182759500691421,51428221709593652750136574635659367643413064377329320302393310,1372167394162017963847992138660712724183013,6106159723322594537341626484487160357705381352192370030573,35049261689694742664409618054461424,51426725808363558581926438137163575393937225722170669932492785,2387028893689268060276178302963,85080896432375421300968255113074325492,1897311299071433049006505540852906288482992106887843423137678967018576122929625077,23192507212243712217150083018271150740920663446138288698721555811206845677627501885430,159656301661703505311415162948721195617505380882470723842669823726142172072491464623306749,696973397761173752458366480077894745864190,28272842465922385129612425200398742720405491206355078306954164263559018495]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 81691363510646077396129600989198854920331353426020170288998479209459810476250177459972479340803260164522816976868328001441217019995794132142361049520408486771790058840057544323657996207064703398539664481721838162177813096996671605749280507210376828452088958680755288108050928713528508648270146557736070397875880088575616038291401797467282515066167063052146040077761257583637895946555866554805075224983612102104294277056742957631154685823850476712793717831017520876871544770662524781801312405457696685455959977561846881699428596873252857750949297048844196311459412251373020462153915209705366755109738244537981362954101458248981355758584243878199330099483217659148376636595222063734354289631490997111852834935944491356835623525810754296339556030017154334734623139247032250534210468084063388156390738986285344558963300484353929874687189734750482989513048937875329246728448702262709714046830432290507236147360640396996156165772192176282441064333896373220542571432340890760979067599120410585709652478905030911202754467637979494251706785569943558954211458094136215256149770257721087106701784464282345166310674913818112057514260643239713239277816357792316852665546555957758161739617093563599810179767798804691360337106801021556741781358875458625076868746158900215474833009083895453356083429610362463721358681585154081231962563635516780189250911571112825465791900509642450677445571045385577951192076237060861536480006178632840552086330386270533356487633757602701342538420001847941990719004912812189282249521005384738260554922276851825807922204544457359310387728314255858868269285182957210459061659272852038832653332143105586197711582569729406836508611065844156558859728349154757540967724734090941837947827454003127588962032155370164292799709901899855555502809170974013641858064900411698357243495745534784835965014664790609726215394712209859176777536944683498243052922271019960073037302476174733731673378567074495112111038816680663442588522322259946465466339480539651530535550745820108784353774335192456861034247294366403913201703361109809760796012291856821457445542643699444440891043611911676211350616860978233149714935306233007592009370031116285407130329405052530225644722868092399781739823451588311162975087161212455918668671677192269088924256621639254566307018163773800036646726630604465790196147659928327448382701648451566461586825073603011170000569772871007063399107337908670052699851568403087302841991562460818878456517953740203520348548224327226653486565104039509175803867672645045960854873109198136353006566858114992762150797418164977092889465514507214389362509282455824282117876650502767841417389506058064641498089650521215683842225999862065710836346475895189705425090137265361671367898908684406511331672701044223295264166200545698453546685427098718188981111617825224947722451298021579310094298169363446033739198362836482196552292852405350904466071881147549040956258365180473628451062559654989867018055209740535705048717406415084049594138341652081780469408257584)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [51428123453277390592500374589321028307713437848283665178998792,231612009389652545298984065264785971572297733766845812624479184353656252577841,28272909926673324302428904821292804502565303376028265238453364945489147959,267797478502796073839873515756853411708726553468896931563861907341238046865465,28272909954654535713513528281810250103265912262949627124608865372783163526,2831228790116654463594658396041790498582863028254522814895218724227555114489952391,149212513697097985826152135737436919038451367159725274994002494536932366027977557770352781,10142323978210382970821081371687085,3451282950033364783011340965180352719953958412508488005012041479141550,231611678132848730290393657089420064216344770711262611264224825064844290341049,28272249347095908756358247537584941584678347740336692892020916248185845948,231609579934538047731855972849571670204493907802998797057752785996743915780292,51426725808363558581931885978104349461779590267564751804381384,1897311299071433050657233971061741078672401084834592626977495642782471870483970252,3451189148238760115439303650953570590592545074659281502403395646306509,2287990063768978781201242536142,231605383187430792115051945904895608767829556824041643161279029005266602277071,276871021986051799087102160,281713662087026933195389147,3451264850086228344181022556587363288249628037205536783603657124264156,28272761658493222031276376946997562074737228233781834270309813218616719581,421299188334685186948436399456483453997684598759857981534720407774,421299188334691173259142906834836416290759404655106492234416437471,421299991901787031058991057372463834316605647612954176750888597729,421297179612979258058553093228632223673938894487774113312443644130,421287737822114271904033536279413051829863924533654044759888935139,421297179711058972673969980163566433411558682239373417132194183396,51428123552052613509920921663437603710963301181290340817484006,421294366931963374440778016640868447564750429862424209405769070823,299847992139194518105274600,421287737822114271904033536271436710299493454016050852930145138921,275661653210269060995627242,33060024428309432023275,299832642592404627414628588,28272950397857911617491511621689152368290192196972779074091252949912959213,3451281305332276483934793903239067454915589156109770671290086434552046,275663424097700137112975599,231610463479350704415088423564198589133763855108230185286731970397191825438960,20203696699860567391509100359104753,3451282953449015445239274920240561295133438709560996863211838304073970,28272586346429047198531380149703681562415006381401511792756834587007957235,3451282953449015373402450182108662655472060168220579045490714383661300,28337225564670246959349,421299992195915427060911282865510080540427605606498679207941814518,28272640266322381499813965197517932129467214891736137847764733901197981943,231606377079349587073874688247697377780724584862558784103638340450964768995576,421295572625895141760569107799072777642526478408980678609733073145,37192095100820371585274,28272869491697671144967360048666205836351375482673790512748561932874070267,231610462913188533194869521163382150810897125229828117268355260957706878892284,70159572339251419735461977053071744020321944910077,304685908342177011812841726,28272141502371922865678780624402620601789422499726179922277279761809455359,1897362866712062765538322146898858628813383879010937008355046917966889947793635584,231609469061712949246476002900259464703697649383481561371411823820934370212097,167501714102182008230728296583543568642,1295922874538893641164783074424582957349123,421299188334640289618137594118836236799623554545494151287000185092,421295973992607276700324667279604892429748157272520313803036342533,231609027349946754650369063196140878484303409168258121270109767424469840083206,231610242596561966921175887200230027349599267196637011787856876916074004003079,15543241085456478046024114651205963931004886265461460790207866183690334822268187097352,28272680706242382225773657198040562654923837637691317299596422806664296713,28272141502371922865669800792967450201533032564616543800108321963205114123,421295974360472057022169623259717344736798722387907281881579043087,3451282953448108127061695256094626782315487156325170573577756622633235,252573766324358365349282878537070393621,231605383187430792115101075559788033291801685224490478008820387574339815356718,231611346848976364711169545245916136184107928272790269012293362274393069631791,421295169984137736258074213730487416935588331142747560663328405808,85080734004738746006905368801891891506,1328616569487384284585354351132468401584439,28336793219106019391801,15543204033798498634473226039309200510341001876221258366106370501807191667947720849723,199394341691709546541671671813402376509,15166140162147820811601068781915054640019454273,3451258266662173520801513253190277138035507920665279232961103632185666,4278474325141597772667568863555,3451281306135745506064289041010048501410768253704825970811163121203525,421299991705621615517450776124242452548291266214507058411691489609,295011108070923909943048522,1897351107351089562789455915780135759153890434842595261871521583764015587112958284,297422760919493896913402190,28272586346429047198531377592120483065257569216430221278110891588202182991,736405378670589782150498047609630742251907981031946577,1043086268305198437573670874330324971542688201554935467898050505191514310220112320375024957782,15543226269498356045936514899106218587514000981323612104301061507637640743827134658904,213351479175073726508293563716667062619,231611678321568356960423606742872728125033293834719217761859158631328087718244,3451289532052280697675738456833950948680288012607930882039668477966696,85080734004695224677399261939053279598,28272909956299839182863918162860910540137124137397446388385967424442644850,31568448899063583537106626132385869464972848400304799627942351506131664984378494480640227659575305798943311032465840329537914,9367358125867207164518142637072200617679968248669205576093,51426725808363558581926421521651368869732817200834961109629343,3451189148238760115430533079903174768893179011536572590016638588729802,3451222058932581874923426298504412833228121431351006490666660452022731,2931567749578026538715784067533,1043057917419914254507072843426601465684792651403357517715801488540442437952904890792694266347,26043881732821378235887833511901681,691536855501643858308136536810458060962294,19064335816264037941446226466246638169143553030970772003146287933351315983010397043193,139587411930068609493923075870006351274154755275259,188998372609880917198582715589383625198400628485885668840853504581444918693638781889559036,719032437308448233498305210060133456209099143507994591128363355382324354966866508713733365241187647273471]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 2172225977583538700625359602778121655834428468111824663868286247801027025140744938840840020251363139747844393225161986270970422983494372508885772746425375318512657162865537014471194436648984915280735991405723669196404498541204644610642445781217577767697307615743674342708928015932625309336597489558328530610246175917134791831620577933085222854341203777584131139193363140455573114147357478858328658298253397446732558058859586029291418229045241736733921718344876726043652727826265559501074605475101577186902331707254336580291209299156040138246053627687707233064460599740462568860363929392730215218182365424403420835455615792152407846607148383955035001638512659404824401983106781891517067900921615200137429771220601271516721802836982406976183655692115233605998009383468327630641937119863241657803678023045972563044449002363602363890817752617109834168644111106776632145363956873064160154893233607187550038046620840954512545198049357803214969695949265456757284365773092395416506914827838203780809028584796868765460083247172486784739445144794146216487834493506271930318386724292335382861878075682099679466830800362570261045225412938363226249536790541675705085974348232675514653299494923502158832017717525779983441519924148248289770092857414476862626276259002092458511926755943513894819083034025613482458936920121822579557448742154985169393847178377660609183991702095250498657492178774616771773661362462002643978147239271980041392269293571012623066221760397575381819015110257913105633845305274605394957042368638026894890596450226088317584465708303271470200691563280942550429368638654218900958071476849556753032297244999452672367674699154668356571169609829570730304392053344182267681665592244122121396928910569632481569034386740325462715169627879369820808186902977590197219447640336809966464594539531586492893358958500775291488309587965504732662064682733341480420948329667654541383990895878790873440560603972584237261750007429901291875341959071372005138784117057675340837063016047610149540716161261425174190079564775264743828436828694232775161773854643743062931019930794960352122660668351325806690525492020952464608694668657529761810854032349363661967535448652290111285246167796831672153846884714715171597969064647541071465057572865435309413298288812519763956274043714808604528885290054251040691329373100886684602428278744319688156039268471021349288218502119652253323212075321442117544297489135801157319788256602169715968562445263979299373609554058949918829138742876068273530199097162573015641479751274887627757068358461627910359582963502440309876350042226319125767568106776376342925232404076785596269844550643595612247013930454683439814691867471794371172775479960828167462890772133661220064904919714294205715650216165662583975177719335562654921303680910436015849089087365716209715685788850064267997935101497082118491319365891054970850359537126375633450936463340497704584428675929957738186070644863437068809915465975243827390817982666536697815302101392547822836326925854754696322933169627596747654155041525637817803466510008690139477987696489076635040220287716685517141631137119095319314540273207043205915433719378472775838280251647842984709971792539065372683238668443895924147795180)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [15542774161993179537461293390789649869274983575988168562727334912613626088146959612444,421299187329248383733763068627742171601604206809843491190758357626,2466248593722326672720104012411,127330170300706435710275051768053610188098039953757660375844051139163504492740068546886276,1897367392159831951534960712869639444929274693427982762596467960331010473186474631,2535602256193681858632277080712,275662981610126310831700617,24340010744287881575528233089514165,85080895838114635599865745832504474295,421299992196014202283828703420562486351751422727435954844295674554,29856974740725743968921741038107325,231611678119307872886438412594928544497408115608578130100920564219963040512715,28272141502371922865606926990343664112594181055279258261762041313625553664,177065286580059959888788999302150254959306135305977622199445727532161888928390525521312519,28272909926679953510357721973275765859964513604906816460850508027343059788,1897311299071433049008715816285574932786424123349249036441536476541575001675905939,12283147805457439600471262648770887389117285445959139453402952482515103299021506871811629614971798,421299188138415009873272190282834019508123159042518501117987830773,4090307436956430621619302415351,1601237603804841111933769194005227578767645499553974628020538842115282662384645983968923565051,158226285564010403893314332994203598575099188493311]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 371779982743094988251310101403748502529954102432629936403192315020941921536130495853705548110363404655883911568990248219008861293861850715449472839584969080102000864520488362665567179512925231284509202798397125294355746099357416656159132075314838383896573651002446795108714947300792988588098861344719197621112268207369350878719057122439159745072649883515419339023425636162192931214816387857211518079766819334765800281542437387105226783102746279318265908118416759160928683766266751394097433801966328250870821663075790934558097672762429176383512312692225684506808763211942063243013181697000404148050040294689535221782254938720247446240778984340152783661797755099384857313661092371168038630094082501971067800493267100923434648210449383681139732099110434072400168555387246479052695170954486962685139469354005816406963722900733532574302819284540357674373156824650060834894470904246919255379659826198438286828189431222804708968280566880160245475570307990402420371435917977552243858041564969247583553518061576505964887778177401064113081586987466251458575120440433883062036294513968067223779547459632418460369647563173306692863197405385665130231295266402414153451779371063702313876573612599741936558421511332908893351974544319372229986723069610878468434985577246712867152455533720794240769090534938014998630704242622270665396499023105646331195566359348977672732751629905044773183510621579826354176733276929096709946097847145049170584114614796765705054547926417005173081604979951402611361359203612318126031366730852494547010055134492326931381738378780783953291199423121971435218424813749869625966297163830753687483882405607675479802779434804419143199870730354877958727605859959461379079288260091675513625697948420361285478667326868492665985350562428063793355662041353394575518958091672908480974043574743925969455217530611047348015424140604540717752092673054973876566570406901751485680027037223268355367227433073978689158949094410910457914094761977700277550773888178086593762258307029474282495287139523309205314879480652480499316820924413727252470063780584596887661521881114230936047487618670101412876641197894509479809024745495288671276253473347674408694277614157968052382645805355221749986549531656486112401008012185376302073837272142478913168579289846254032310403220580763386600892025262716221369053217678054637831252506698643982214936953642439798984342940467698369763731638697862721757049109684812859354186648729392616698470419893326871726234179493799314927368372921887992125565749741633973716886961960522203952160188550492332497822694531438440549520165159521877312497281848371671583551172534783025507144762459905476588378358655148390599404550088049621382326858144216469588729014250590456030506271637301964564881506227848653930659577571682996991761902475298576353561748161130507906022938860364928365373084762972754103064998562853624278107745740773)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [3109858921414632362676747090978,23860625772365974810612566221140454284928718207028461513584057980185448497594373848100,51428123552052613509920921665385012146986951362178374365003197,23192507212243712217150083018246624825225262668151383126436656990690421799309173177802,31568973467823779460827068821322209128401251014874702224219517376669665930250378904714303390920736118113053283179030180052433,1206052624395950811197690730453809220154195398388060069298937989979295652037854567535668772306,206902009120633236316176476522669175433037584077874688067229234215352481971325046837657045,51426725808363558582057110556179161668270877591961241186680279,855664521958831030884044492932603468849290027007623555459183303959114452914929541245031543860296541912536,159656302084148327913982715494778029288966492150071133939091774762835309078013146928463344,3486193909219849949115162050034,19489294688002412238471734718255788119355711161471536171560268803113831740636788637174,19126724186007803338757456822881451558120645528151130525698095255573547460828970491201628337177227489598099938381407806403199670233873919]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 7491949892416987684599546483871751833879787923972582441391867466700925375000417314184469073680599063883179615562747033535829477130244699015874549600573238650933924362594480885406479211225972716320212874309065083766655495531110219503201478727515082845657157588888154982416539000181314985108314058131696092231323585885760859307658294857729481132217949881004629949063824134170283780264739008707436654073741670384490040685885017591625640980475281480248837216997160573391715413975255580844259669486911746192048900612932918625240339228956161218612217377862644305412329314714853380765180661338266992206502183131495921190373688956032980368143174365857528281573979429866801990383963060098554387363390872103400121175422083564239103328299764188990637474999373815206904851428320204232151897899875212145216246049073046087344138028603593706369173732385409862382677104562833163756827636631190824547450852159874139063313748531577879008222271371494727223788625066994494070220721096332224882279420163510279552363498808880922598225364621356721919517919805000418338703735838355143171022498233250642379177020120791778662105640382889450066080319840735978935016944574342258852963799282957489807630623277192183179382091244930338739244277326465609128400328496208682183198909445238708873852752674183741000251152678199856998932300604815458435644861727659600870649991699356037730508925735990554713286890980681231547863877671307982408795978226487110031463506834686330870640271864651986293600032454421517367034572317619853542319988499742270889182461894234329989801727451061477211695587487296115315656949276804868394960761404287877366550381541726976124792720692724129645870925167859921377853321809693671632982895934831957439871942658066979980532275588226579695376662635748672486944592484746385036413045284973484662351125712897027282558971465812067577426298932699958561976522987457286469838450038998837151590049231337545840362952001876518184451113639329832716397965181509048480213714078368177385952308820522044391383884585837793276993151424089429614196364488174010189507383905499784226795672132155263639993061336571431908513424387434194402730628612482953836606765503793045088306821220491464180849957330410992229776816952400705122916499701406511465890166953831937084027860471817734367908108759224994982249454234959372722201864916088911492012969334669501992853654897958378357005081721673524472132891823893785182794078355890985983771824171614759763182849803475702521182877273978450065475093505954582815265562468177600526047607397969137963635034905222423363752271010575390968441187283374260347215640720455715122048329362853205656177326198675326799361048314873436654269762904693440846947442509129346183554070731076334407087608438969811996856194320960486880914077218221860301666103448476333237693145661161756556)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [395289856702495522858488887913504922365317571284134050239585650120683969615744862660016689876064381681908105071312389,87771980062377857403019575616392181034968780724875149916288886767662043578249847655963132478872305229,51428197013063352155165560502882527220965669289877314556870287,10385831779219303918521697246166689,149212513697097985826152135737437041680004658007355781303030980787639299032914976228359845,960894952989104017129160329360029908008913124459986728,257528356446190113173716889,6277847101230150218811080882366598575763842039084551159756,421287737822114271904211871454293284984418566809323111830326263757,159656301661703505311415162948721195617505380659250911069443576150852046606118892407144414,1043057917419914254507072856909865808374760952248252405555600293441587409804894617775683649514,28272869439033691438683146814450126504400909956753107132880641050851852267,212686865038479994162790933477553127404,275662981177708172392677357,309521760131563356987113454,28337333719231024775152,421287737822114271903899633778983405004050832386148573237986377714,696982703330798934585419044165379387539445,696972068289363150149536958678749095804919,231611567637446430702175709746217564730330031166214336915891238215755813142524,156175039006834998816327487211492410799858850155472157693545819860158525541966585439076349,22068054008985422447789486073200638,51428123453277390592500366612979200823168059537471661894189055]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 606569859802619621891679277406662762477112068290563421760392647199736396421590904803219177498232433858680998467590890981717520538452213284871809978054402707961374093134487694948405999361075098376858497935752518397916154974944908720977173274703350207618313396480428214665659425479936662961317521981628557606291398660747556818812803412857284632686506809827885294216448025555509631596229594933895082523236016222414284627627125958950024215962219841084177150271074000131540403454500741441223761616393498448303082292108544282574682531452971764399549501546058488894433989233046443449143270621884592964266125170866279402431025115082052464164870968977311119701710157459278008958370632656976548548035660862725285470169634469213551306509923554545122670092614728011896848878849141525024207144918643040088221198167909625139770999833862629597192502140846759116912803983182778521579762659739710557609798156414225500396245029845810474694091583974900509059600828485721249256524593892831275890409757160979765908061820303341021332120086266113605225798334278705551364267296118613409626174209743791044462549978262681063967063264371235783775780791846665502016410918720640385679554097984549839631728366970618233126086572993994496945800900083874936264530022252423029621202977972642619247463363131620597684172561195387697631898808832329676920712426366315457532083180291334013135725918309536062050028414317011052080598349122725899292061377453248131218764149374533776578588829030065367107489291577709311400857126594171384490458523946718489937590773594883745746312032032566584184170393092825670149451551446893817430222270751352182524733906920717695585951114056894092302727085663701856023974793093928128811415264633499986057984829752137442711022811060620641233837737177706537662986807329002900040819224022360953888607960112739036486915049150615582068899625849023376872868248988310213796488626581530776925187881446962120283557490727452504755036654478874018846850985563367107417494085216097511316734797371527909067379757244754289388840148254040732285447342378593251802314672096936083437594649035709347799309847577144814495789101548327761944299301052428139935171890415811319525888574871840455117318232667678016023201017778739932657391859268820235660499859496376024356210451483983917326616408038724497317376418983183631288735761184587375876273463024777610594534336952841607027071148559305930330723024077057231812156823067879817286820348388036620619963182855133700587595645007379548389483043997175340448138525431339412569412615946563604356749094592582179089725174005722736389004407297998368827830100172103689559732238422320969186162983830741359751529204679904682392166364898221442125144903965036153065979252475690272962512415388338658552273167592751924077543242180052287745677025516815565537980248019219635791412323345495343436087851457387166718601744747001143403165305889857844440712855293948341709248949915181)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [3451282953449015439252964213733183608894811240065901610884280306024449,231611678065387979351196311700582148553063477397445152064025002094235168980996,127329866336247199193094575949162963988791471606802268275433773942754334987158931926663192,28272963879476749750132614998377722589619842404309179879987920435508854813,3451282950033364783011340920535298204558857296618502087121690454048811,421287737822114271903141381219644009993571259480256247912746500142,231611346754603386736983872043747952312347457129178349154973962586447146303543,28272869480171305347184388652150264575782666747788194249761802402374533181,421295169984137736258074213730487010990282185019518892620878626881,6277676490278754709723768297013091420021215556647637139523,127329866736456322159295230080710857680972725141483304195966915516097709364020561472012364,28272963879487597464666755846129287451515968069616750716533703025385455693,421287737822114271903676626326998423370379819444005165665778843772,1307904425398444409667078137832803213478253814889160393324298829538461584823362668619350458667,80936821547430945139355504344085273825886748956316963570740472160204581384694712642939327055319875890,28272909918445801515822874610473259076789491094536567176948470611912868342,17354694318014740848556222448045864899626539415615370308431111727465605309355206734865460211525917302438131603003783127877679740633793023]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 363282022553267213716573199645903971074305661967240313931116298551538406207907607805938050453387524430523155806848485640588282788504274828654115559790052350619468017876186794491684663602352145647721772649678356222942170249256121025146473148945600955511567493727721704256114044489109993829087256664880601367389161192222988141780779489547019524547293967407799927280089136902330499692591441613536973117951271800940190256165857807752927370966586995944709643802384860542088310899541868401395354097653429404955968453559348185350442631928082919877986604423652045921649905163556336410799720586611912570575379111467273193959972300235567326379809859493875635308302755905504336127884381612184372078135843530491424158998310470336544115051825900438480143975691176308084593387670039390134917408666163155909549493298318034383824984809058685404525047020361706588746575521734271651127818809347832747570717562097198562464360019825865235955730517428008649563881081451495297184113180782470471162456628449605575345923832927933295829984611457236258277494866978382699257391459923470353839228303961100497582278106794680286694635403718423644658776652262757814478053377398157410493344144715763460782039385560886769283196479028680963975458381454473542387207412475910904954278975952644321990531098225912748762851707991388557819729942046048916431719839063282689284507549713607297680909348718107595712187787768768608888112813879728675014599896291150699894364176724365882640986415632456136906767405334914974378535072104920925890519696791577888645529390601469782771054214487709078148316757718806410254269040930272285790753985675529682081414032959225490113245136742999737697311025614236982084461756988082742710926498550965007749381185200436624743072349456190588730977285606283154652347186632123494231975030903881936969057812929032385048647743732711124635677005040223354535156451963314648798434527290499049636100218705406534738681545711346508113225537657465840941261715308153813625064806026532432673544213342749507872531196149800851557929193036809406836580172144842183298440266558172522812663898656036548641574262657277715893338639519948665029569875513590031395862134174505349306389983510986380726382928243187667931495907781100824343423806831808293425155405797469373517605325191890608528370993050293601911137982783237379457831556412990637559132993762173901230175172520156634557345316473906969960065755178302483646999433334993243099218734402304890693282335878298741120095671004787814878018514524719720991540904219287123690581250003360526506306732825738271037246394517812239164130477698751773968716707472554498674207811340059871982309014741540198431207638282930418302195246352449853349592096605969333141932210855255462408400441764295924838160513588655942942405045172465918403929937464051075997446997412109291465571831672045257496736893624014217154166)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [421287737822114271904167242721366097079493605246003429618910413401,51426725808363558582051665371260470273651032837575726754873947,6277676490278754709715128315040484622289607167064979817058,421299992196014202283828703420561512796090447447255605376233947748,3451189148238760115439303963213006689638206143030929227058545981571699,296213834991799473751573109,33502422112677936677494,51428197183674303550674663099642423828311741732975836092875383,6277856080696209979878608378397779597840403996334657815161,51428197013063352155165561167496525113431427179297891098739322,51426725808363558581926438801777573286395162174083000192778875,421287737822114271903230611423027486309767284137561068888121950909,421287737822114271903230611423027486309767284137561068888659510109,421287737822114271903230611423027486309804761575856915134471914492,139587412267661287622159964683000001593496740643837,45058051340997039164489516802024298096473916684409979734480623115805705214,231605383187430792115051945904895787206459582251738067215973893529271323247615]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 543548473269373750045001901399536430395047751203309839106434465081175048638458221475165485829944963285295165690455369271082914924198409872201696766654427118878703749540401444295488113070430873585952941857785401075210760977782368588550473731213018742803579998360211597162153827002682483719516053226044324143093649278103189226645674341309018764602497555246080911685048029746347604940215750724195142096757159612780192686578056058572891168317979047985555977861842870237243436303531327471781942921209461295853191004388035551861787875512640447195210037290934052568285131203553271180616507823088521328606528622651780814217559378948007967886259769096795710039490689637121917125151324874289067423811996967959292564243980862945380359782722386685256799017809635390568035074901570189176816948137560987165494214796808260994072727983703725726908648644171318558214793638317860804806506508792853758344354740703970253592864414202842034212883686962224140262818203184740501247713840586414374149595511483914531310510961379715681047304035091212542121449704241619751896813472017554839940884099569729298329567983757041255738246310120774528915365477156225714087947515849399204896780041147748892774949965424142586911254517159528355247219047665300626845338816963904315738704709764561772778341977132415135723468345350359247149790722166404615411603263004825539581491140763129614083606189268380230423759086005489506541722360496698071739065270198768357156107677844135441371090995740269774398055806132918673760573174371247114063029915600799663059567655792594174185879934673323303093597822789355352360979821043455396241660073078025098869211172819288503804321389890037734145125295800183535655232951633555215064507885406766718249963448818403037887367405364728018562368630913175102849044484574508247478791169040383658618830556970019730834170329186991280357764130901821679072438964099932667636409806671205356099174052804134444230473251870274279207216940260885932785081657322462040016059931262988716184896919250075123964997879888971959800415176840151447818615382354876581449635033983157265509182324377808528971946805526044879177519519882606599298221458443506815331582470410495481396844750116625834268761925812567655367529320014154153467470921380681079390626851920406488637184846808364307241144033310277589464390311950594525748938006234580191433401890434839470170896782856945403953807229667851932174248682470606102827454032021977870862589604331069736865734875467946930064534394439787141942519583808899662074909148438374975990335693625854853917279896982933927222929839881383952152296304443288175119033996034676174718450279474889105745899370429101317327753183625885069239150213221670186174211298380923554287214973868902128104392157846680580983305263403133451734475695868909149455761279440872724240407551040203064123386572625207087012676858246880777)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [766317930942230799525042332648858947859074711339582676,766317930942230799524879776257949561125769731437413590,421294969116882203884289770984560854347064404133829201784908989657,85080896432375420562882314983726007515,34978377817952538248412,51428246052921390748248514782971890047313943418256167049544925,421292156975304750651307441871836049116205563025990486245206574303,6277676490278754709707816506536832991465495345741818152160,421294165647860074389151869319132616217430611301126398197019755745,421294165647860074389151994551683625095387118996856678979543811298,421293964780604542015367426579189932924133400504358491887146288355,421292759577071347772660770107620677052181508852113154792519812324,51426725808363558582018998264036060124334165412939246473757930,28272869476880296232541976567840326209338088635605847592155973909004862699,766317930942230799524879776257948970811929579179951342,3451250032510056335426143958912824679058734948427101006156603636237566,51426725808363558582024442781906795139749136666779390156653950,421299187329248383733762965181900517998242523429325309857909228936,421287737822114271904167340742626433635516884862902234754548417942,82030981167323528451733266866234865215603451808461903518383687820002369502893775135982179903387256223,421287737822114271904167340750604235568713131907314163214133413335,3451248387005499014220101759342143746926249459094031659488059653015035,2831169078414958139379284754671928399287504847468741286573406598653428056294999551]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 1528380330467975990625232973054031321223156697613222987844360846185509489257191325892576115487068239121424326046665971585558786990169133379005498413427732650519415618582338565564463860747288597986878718000794286706132763951035895388963759234803320907004496213998543192935589282966350495565442241063256925808253718431203341735217011675951770763066936457954408640996159387541693500046182921779265547210695048267273130331688681375402885670910423519847690087703456308509549420206639734272734890411521707008669677714625965562038301352860578445935155744712594611176021585050138658240128260753342230588604439366968774469620414815972684371738247645933920436529953702042101874506988739526152718940335134042485089975699908185168878773447520004854751578385335957452883435169038467197403218972978968789774825861132071938113799985245912114274224635966314101146438655380909885130153211019716565799157747079584803949415430414920198632291522999009676756216598045800353363528372266593391579142989750785832743757812168352478401437797742408980184849715022818348097020831337550354323378247094581885216218558194274758254022019693684411481663392608237227219930834564992783708848948564941925862554344683247279464622761160608273283019774794429722016725897835910936712166456581555806828035228552079591925547016130393976617093377160299644371010145623569262815329139385572073430280081383828581581746427512425052304034187187877118762128719699099273165043815486069108041769562987177649351096055706421255843499721083996229723794188474260707701655883697818153378754244681927096446477462445340474642643291301769385760130718721596650023743807537792412312837507270763605950363512897388058169645783269040872475605573316114476773822947953806415809543276420853980298405625289508134159525814623181406643334107861220790242353319423047242165038533769115199558369923700045557836364726909052364778567148673793159527492305840638599437674640277762518749151780687581914548851132285778157836202149668690571857010226820822938218288869771868513667604094543304324894885709417513783341557142486208529743134224101187438898529543992930551103114846993313003632387168219373731898112785571226658418819318409126610734743716778177339613787418248413182444015869265076481235202351676926672857301329248025635641719756403072043618657029640340453718929673907023667532453842116160031173801515743618175560133511522381360097694637435781793095675580455176683580592620679255526264033050578222256827766495862334926289140115117594013142581736198203087057471827000471795948124815487116382350188443343266575459457702054094495103950176062683461735088755791028026800479341882050953970756489678977166045130260895371266050871046196436883657451976234614445092490938437150664303754165546090188894967328798070118170099830008130017585500094466184853681728274374978769925015891041262955139607001877055443364413092266123393178813220)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [51426725808363558582051677336746390824641121168395087212103215,28272653800597968142066031681494115394054266660413579044873738556957705849,51426725808363558582024450095094730500358496036475834773980929,231612009659252011970490463204878294464486284427412339375794616238964043335428,1897311299071433050657233971058747923229928078649811262127805071920729317891819296,231612009659311250737229361994445189707706493929675338453102781592243266832221,231607812642589719511167018556659953534825044471097900567393458244790521349983,28272438066722377870012509116057569395359534594610692602292548477826549632,421292156975304750651307539879804348915062750913804140008791525353,70000300925136395403740128050727060705787386801791924324621310813390935837256582282405540454359615479,1043076816370734727695293607257677741297260563554066381936450650667739928463019410562508834812,5621570167838730511459976857487805423469057254510277116365279690409983]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 5967573156216549602786359409345644159041459392553147767545665543776172680561451909608572246559007394314915893380084860358432573008319971176794848235741901703489682517507716541162955404162500906803649826486429003420899258010911518801396786011495584865147186366482611162747976670839661090764606204600515537138834397352922915987821917168904478754176981410920662001192757501540313105120065751421996004612925467942863056499175326529793329597286415173744099053342129817358511775691156257574582129162869552843385319926081491063887509669210244772410839629129628651597540579526808804395083127657266140445343981098365031637025815770842783018150999279147005142886592531719742198552711359399959009412120329234898352654713168584162810108657438155192575023296741785704748076098386161184121240571747147962405581906332273914248530802651454887815502978688059572061225869739909071737816015362973811672482032397962173820106758507534026076007625908852818290864234934790960511530174902750816016803967429828784073547618931606283014962732620111451930295909557267234879081121454093513550068667780389804066513766591007489836100494768029535042152878486404314827534234246348057622577346999534536918109297746548813689227608624440096482581855726133148647947063290945811839460436491578624752798327665534544561206620777755988031355067660316868021761823509437941443222436759450051665102953126918481357407091422351496579524886008132155680971629263320999231634600358896860386097903606019258176310058206936332664441509953848869333991118285054796762148234879254885157297099022047339767170586338003898879825340786266626630640245220202313809288653449727248424432542814504064600736226082519787575057942699737100159960454594637697632294453924102301747663332032603259724450544212408159711548582118625286396171448582561018161223659590513489013806300852814590931582856877083616336856676928142669881962241016890973756217651682762366126792049149805635782337009382496358171272001962344882028187956854622779009227968519664153881414565397856580023438335002928358346619849180656351620412786457595953174866865300839182141881734309595922695552976475657690966058496598009384210836833803535709371642988131466213756132538931036003822401485577732819066066692903661152661125240786942057165806916053842259399791574699950707847955649971219806985828790046342832009960623041775580933318298177725938029066797909849429091063101348518979128442805992495444896159121555161501864757483583952373310277035068027834525299142668669087056249701293308391332946066746477107856266929110986158575032489996354742138918620654223410772092353131067046196759534574208808719213761064884461447546676506287167883889505530628606714046222268949581392355389454084665271280459143475401783742133030043393458654620297801053828161289057864275413)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [6277676490278754709719780613025731828582658284517894572218,51426725808363558581986331156811650031841238710749231140227375,6277676490278754709707815127105124014110865142126904527152,10304702140805435124603255132277042,1897362863067495810882464843867829513095219633499516330567670108062149697529628980,15543011324998991244436637506992703767768742814567146483917077817614233244782466353463,127326405935048126770882917103255103561372186553741748725048844137255688135522101664696653,51428098933348736738278624903734273155062292399679550579460548,28272141502371922865606926990566807696135853261172880466889263292982544846,51428098933348736738278624901624833165148660727705093524605429,1043087760395939081340014632046329831591015142856043065079861671516812867302741568243528157695]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 66053019738323501364084694488410080020526905565293610051821499991477693407718531903433976886546314736160047078169405652320215926096891928914769401789615848640306079314790412322439358813251247723300485594871077979202272193939639706563401022866434982442686248941233759921456059168050799859487357748672228683706153867835269397093297327626118900693661607185361958677660606935372009891587725853355993787133206817376679710535985116325677406855016009667857029437854071783580077001108768108693658143136941763343634935113126236792758585015431199428571326014868990571551369125341813181127622539260272927981129301185607845849179809881607970938317629486636910154545871916747950518665374111512422337601549703926134469459267771864276017149352120392116663339742872029420864645020120985854107337640244049207308113779826169356308068357007912390204146524660691708555674040021315805411184775780746723290452207206246616003893163248262821193727673078212094913558472905766496120768155535249130509261001422930018579062755842504547378205588020562831398379095976072369652580313689156960249757669195973016910302635762717546567213186368498163235958073182781596950978901608355777824508074282392705714311390702954174660025724507271436017598605995827337291833787595299339234013386892874233872393432834022877807441902102365653369091022662503323786001213627664433072023208120541842034799240871821844444885688607372231578423721666678092655102990497771167164454839897719812782464148147123304369271108475494145170536815543925462473301682453855240162567439903735575350411260592069826542616104314765452671861663940870061377944086739597850751055786566116174755358155313606579486642015834477804249099458339976754790790998790868183810043155256245609828789341853384606917366653370547528663572178637400794416166761225608511695152840002739560103475251856654861191430072351089758791696120831185715711188381601637606871535710768474519439660455489776840080935622319104670678184441682991858253087132570673730105352624108332029969536810819327316170498036224815041936525161966297573432620992733073002520061433571254437255511889639496114993970817932239621210357424941578447993628087537222091085625512197505290874945675538981559816431891074166545357581100814976663860844891430837491337241871869781880069893367632415227394381393136739305409684855737962350450806430229734409800531248128801166588409873735384319068019780263984033178084993985749162293417578037408173305837957546314960154736562670198178546277057294451214367580405685524251484716024837080699626138419355448726362375646156929485780086534460290436321920241567081605672859300048685852789167299069869831935630941297432356343182415505223580158301351163525320668585975497410652724727080646731124383033013923749023959381703875589778979447362174844737145979664263077456511630252497745139385957307672730128732945509289485468304941)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [93544669304471533145126925812737911476065622477447]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 136 s29 18944 (Replay.Compact.unpack 136 18944 24094294018944862915030311179505931732663228272600727840992693145572205351376560261791202875664386390095614380044283215576778186160692381503158039960097946874810411784889679892557013422888785948184305785724862104993742285422261281477628667387216628804761045088371270636340232229504480809948166018891271696428171927857401747677230343646053317311759511641024301654913806738838956732734432166908883691499137988142093989456851487891859330549747672936716256760935854675888021466546221874172701044988610267332630827225270985512878898014535528498395749361835028007418197331278560608246628971958529025573400317573231142083438471167007282266905936608832239564160075979963823777183027143612705900866181732936391566668308194641622321111976994838026372326120)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430743064140122955415224882028935725770489143509006453571584 := by
  have h := step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))) 19079
  rw [show get s30 19079 = 115792089237316195430743064140122955415224882028935725770489143509006453571584 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have bit10 : assign z 63 = true := by
    have eq : assign z 63 = true ↔ Seen z 62 0 := cell (x:=62) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 60 = false := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089237316195430743064140122955415224882028935725770489143509006453571584 : Nat).testBit i → i=45 ∨ i=52 ∨ i=59 ∨ i=60 ∨ i=120 ∨ i=127 ∨ i=157 ∨ i=183 ∨ i=186 ∨ i=189 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195430743064140122955415224882028935725770489143509006453571584 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195430743064140122955415224882028935725770489143509006453571584 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195430743064140122955415224882028935725770489143509006453571584 : Nat).testBit i.val → i.val=45 ∨ i.val=52 ∨ i.val=59 ∨ i.val=60 ∨ i.val=120 ∨ i.val=127 ∨ i.val=157 ∨ i.val=183 ∨ i.val=186 ∨ i.val=189 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
