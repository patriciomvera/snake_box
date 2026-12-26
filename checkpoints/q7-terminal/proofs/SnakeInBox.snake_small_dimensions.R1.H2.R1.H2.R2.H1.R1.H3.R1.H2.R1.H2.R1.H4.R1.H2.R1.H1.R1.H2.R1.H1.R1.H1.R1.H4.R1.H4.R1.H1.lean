import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 10939949187))))) (.fork (.fork (.fork (leaf 58638879653990817760051331) (.fork (leaf 20342374440963) (leaf 81922811273347))) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803)))) (.fork (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 7231862348606289805445) (leaf 109410601984131))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 109411004637315) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (leaf 84122371432581) (.fork (leaf 92919001325701) (leaf 92919001391241)))) (.fork (.fork (leaf 110512261243017) (.fork (leaf 111609893707907) (leaf 111610027925635))) (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (leaf 24740957921293))))) (.fork (.fork (.fork (leaf 42334217805837) (.fork (leaf 95117487743109) (leaf 7527046286980775231620))) (.fork (leaf 96217938927759) (.fork (leaf 7600842263877932630150) (leaf 44533509398541)))) (.fork (.fork (leaf 6493974569610265067656) (.fork (leaf 7674566190327676371080) (leaf 7674638256168252850312))) (.fork (.fork (leaf 14844816416771) (leaf 45631141994499)) (.fork (leaf 83023128322179) (leaf 85222151577731))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 98416291111043) (.fork (leaf 116008477155459) (leaf 98416693764227))) (.fork (leaf 116008879808643) (.fork (leaf 7748434236364146507923) (leaf 1220629)))) (.fork (.fork (leaf 29138736029715) (.fork (leaf 29139004465171) (leaf 46732801122323))) (.fork (.fork (leaf 29139004497941) (leaf 29138736029701)) (.fork (leaf 29139004465157) (leaf 46732801187861))))) (.fork (.fork (.fork (leaf 46732801122309) (.fork (leaf 117108257235091) (leaf 117108257235077))) (.fork (leaf 6641530511650192507012) (.fork (leaf 7822230220957683957892) (leaf 87421443301523)))) (.fork (.fork (leaf 118207768879251) (.fork (leaf 118208171548823) (leaf 118208171532435))) (.fork (.fork (leaf 1253401) (leaf 101715094462613)) (.fork (leaf 119307280507017) (leaf 88520954912905))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 119307817394313) (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488))) (.fork (leaf 7969822190145161576596) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)))) (.fork (.fork (leaf 7969822190145161560200) (.fork (leaf 1269787) (leaf 32437673631771))) (.fork (.fork (leaf 32437539397651) (leaf 50031738724379)) (.fork (leaf 32437673615379) (leaf 50031738740763))))) (.fork (.fork (.fork (leaf 102815008776339) (.fork (leaf 120407194820755) (leaf 120409073901723))) (.fork (leaf 8043618171440365453450) (.fork (leaf 18143888236565) (leaf 51129505521691)))) (.fork (.fork (leaf 15944730714125) (.fork (leaf 51129237069845) (leaf 51129505521685))) (.fork (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084)) (.fork (leaf 85837127663781805736280076) (leaf 85837127663781805736230924))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1302559) (.fork (leaf 52229017165851) (leaf 122606352326811))) (.fork (leaf 88521357582479) (.fork (leaf 105014166282391) (leaf 122606352326799)))) (.fork (.fork (leaf 122608365609119) (.fork (leaf 122606218076311) (leaf 122606218043535))) (.fork (leaf 122608365592727) (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054))))) (.fork (.fork (.fork (leaf 8191210140627843104918) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))) (.fork (leaf 8191210140077751713934) (.fork (leaf 35736342749213) (leaf 35736342749209)))) (.fork (.fork (leaf 35736342749201) (.fork (leaf 53330676293663) (leaf 35736342732825))) (.fork (.fork (leaf 35736342732817) (leaf 53328528777233)) (.fork (leaf 53330676293661) (leaf 53330676293657))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53330676293649) (.fork (leaf 88521357598865) (leaf 123705863954585))) (.fork (leaf 123705863954577) (.fork (leaf 123705863905425) (leaf 23641983311875)))) (.fork (.fork (leaf 91820295217283) (.fork (leaf 94019318472835) (leaf 124805644050563))) (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 29140078338083) (leaf 55528894275619))))) (.fork (.fork (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528894275589))) (.fork (leaf 88255274378863047984037892) (.fork (leaf 95119098552483) (leaf 125905424130211)))) (.fork (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 125905424130181))) (.fork (.fork (leaf 8412526040113556504708) (leaf 96218610196643)) (.fork (leaf 127004935774371) (leaf 127005338443943))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8486322024707295297670) (.fork (leaf 97318121824421) (leaf 92919941079177))) (.fork (leaf 97318121808009) (.fork (leaf 128104984289445) (leaf 101716168319113)))) (.fork (.fork (leaf 128104447385737) (.fork (leaf 128104984289417) (leaf 128105521160329))) (.fork (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)) (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208))))) (.fork (.fork (.fork (leaf 8560118009301034123400) (.fork (leaf 8560118009301034107016) (leaf 1400875))) (.fork (leaf 32438747504683) (.fork (leaf 32438613270563) (leaf 32438747488291)))) (.fork (.fork (leaf 58827831894059) (.fork (leaf 90068884478223274941366282) (leaf 96218878664867))) (.fork (.fork (leaf 129204361732267) (leaf 102816082649251)) (.fork (leaf 129204361715875) (leaf 129205167055019))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 6862972516324592599178) (.fork (leaf 8633859947400709554314) (leaf 8633913990596238000266))) (.fork (leaf 1417261) (.fork (leaf 26941055131685) (leaf 59926672416811)))) (.fork (.fork (leaf 24741897609229) (.fork (leaf 59926403964965) (leaf 33538393350181))) (.fork (.fork (leaf 59926672416805) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307602444) (leaf 130304007577765))))) (.fork (.fork (.fork (leaf 8707709976289488486564) (.fork (leaf 8707709976289488437388) (leaf 1433647))) (.fork (leaf 61026184060971) (.fork (leaf 131403519221931) (leaf 105015240155303)))) (.fork (.fork (leaf 97318524477583) (.fork (leaf 131403519221927) (leaf 131404458762415))) (.fork (.fork (leaf 131403519221903) (leaf 131403384971407)) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651726))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8781505959783715618958) (.fork (leaf 1450033) (leaf 35737416622125))) (.fork (leaf 35737416622097) (.fork (leaf 62126769446959) (leaf 35737416605713)))) (.fork (.fork (leaf 62126769446957) (.fork (leaf 62125695672337) (leaf 62126769446929))) (.fork (leaf 91882494582086001678942224) (.fork (leaf 97318524526761) (leaf 132503030849709))))) (.fork (.fork (.fork (leaf 97318524493969) (.fork (leaf 132503030849705) (leaf 97318390276241))) (.fork (leaf 132503030833321) (.fork (leaf 132503030800529) (leaf 8855301943827497320592)))) (.fork (.fork (leaf 1466419) (.fork (leaf 63225878454323) (leaf 63225475784739))) (.fork (.fork (leaf 63225475784723) (leaf 133603213598883)) (.fork (leaf 133603213598867) (leaf 6863008549520194945170))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 31339638579221) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 1515577) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (.fork (leaf 66524279119897) (leaf 66524816023577)) (.fork (leaf 136901614182553) (leaf 9150449853405433594008))))) (.fork (.fork (.fork (leaf 1531963) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770))) (.fork (leaf 94905178124558541550665754) (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562)))) (.fork (.fork (leaf 7010609527555859234970) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082))) (.fork (.fork (leaf 9224227824150619963546) (leaf 9224227823600260169882)) (.fork (leaf 35738222026805) (leaf 35738222026797))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68723839311931) (.fork (leaf 33539064504365) (leaf 33539064504349))) (.fork (leaf 68723570860085) (.fork (leaf 33539064438813) (leaf 68723570860077)))) (.fork (.fork (leaf 68723570860061) (.fork (leaf 35738221977645) (leaf 35738221977629))) (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (leaf 68723839311901))))) (.fork (.fork (.fork (leaf 33538661785629) (.fork (leaf 68723570810925) (leaf 68723570810909))) (.fork (leaf 68723570745373) (.fork (leaf 9298023808194401697948) (leaf 9298023808193998979228)))) (.fork (.fork (leaf 1564735) (.fork (leaf 35738356244527) (leaf 35738356244511))) (.fork (.fork (leaf 69823350956091) (leaf 35738356146207)) (.fork (leaf 69823350956079) (leaf 69823350956063))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69823216705583) (.fork (leaf 69823216705567) (leaf 105015911243935))) (.fork (leaf 140200551866527) (.fork (leaf 140200551768223) (leaf 9371810785588751548590)))) (.fork (.fork (leaf 35738356162593) (.fork (leaf 35737953509409) (leaf 96718788228421268288241712))) (.fork (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)) (.fork (leaf 96718788228420168508112928) (leaf 55531042086981))))) (.fork (.fork (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173))) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125908377247941)))) (.fork (.fork (leaf 125907840311429) (.fork (leaf 125908377182341) (leaf 7822338331541218279556))) (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 6912925767) (leaf 807167736395659413314345648134))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15503794375) (.fork (leaf 15503909063) (leaf 14430036103))) (.fork (leaf 15503777927) (.fork (leaf 69521130762156212991049862) (leaf 57729259987013)))) (.fork (.fork (leaf 57729796874311) (.fork (leaf 57730333745223) (leaf 114912455614661))) (.fork (leaf 128106595147973) (.fork (leaf 110514274869385) (leaf 119311039013063))))) (.fork (.fork (.fork (leaf 8560262142083443753096) (.fork (leaf 74) (leaf 202))) (.fork (leaf 7181393995) (.fork (leaf 817072465783336024931681452042) (leaf 14698520779)))) (.fork (.fork (leaf 15772262603) (.fork (leaf 13758980235) (leaf 15772377291))) (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (leaf 59929625469003))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130306155323595) (.fork (leaf 114912724082829) (leaf 130305886871749))) (.fork (leaf 112713566560397) (.fork (leaf 130306960629963) (leaf 130305886871693)))) (.fork (.fork (leaf 8707854109071898083468) (.fork (leaf 52232104534087) (leaf 61028197556295))) (.fork (.fork (leaf 1712209) (leaf 62128917192721)) (.fork (leaf 123709085556937) (leaf 123709085556881))))) (.fork (.fork (.fork (leaf 123709085524113) (.fork (leaf 132506252353681) (leaf 8855446076609906966728))) (.fork (leaf 8855446076609906933904) (.fork (leaf 102157552558725185994768402) (leaf 133605092925651)))) (.fork (.fork (leaf 133605361361107) (.fork (leaf 133604958691475) (leaf 133605361377491))) (.fork (.fork (leaf 133605092909203) (leaf 133605361344659)) (.fork (leaf 8043744303020015894674) (leaf 102762974726248130400632900))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 102762974726248130400632852) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540))) (.fork (leaf 9003002018649834406036) (.fork (leaf 9002984002601856041108) (leaf 9003002018649834291348)))) (.fork (.fork (leaf 48934106587207) (.fork (leaf 52232775721031) (leaf 119311441748167))) (.fork (.fork (leaf 135804250415303) (leaf 119311441649815)) (.fork (leaf 9076798002144061571222) (leaf 1777753))))) (.fork (.fork (.fork (leaf 53332287348821) (.fork (leaf 66526426882133) (leaf 66526963769431))) (.fork (leaf 66526426882073) (.fork (leaf 66526963769429) (leaf 66526426865737)))) (.fork (.fork (leaf 66526963769417) (.fork (leaf 66526963769369) (leaf 66526426767385))) (.fork (.fork (leaf 103971162662587912732344344) (leaf 123709622509781)) (.fork (leaf 136903762043093) (leaf 119311441764505))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123709622509721) (.fork (leaf 136903762043033) (leaf 123709622493385))) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 123709622395033)))) (.fork (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 1794139))) (.fork (.fork (leaf 52233044189259) (leaf 51133398212635)) (.fork (leaf 52232909840411) (leaf 122610245001371))))) (.fork (.fork (.fork (leaf 9224371956933029675162) (.fork (leaf 1810525) (leaf 68725987057755))) (.fork (leaf 68725718605909) (.fork (leaf 68725718605853) (leaf 68725987057749)))) (.fork (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301))) (.fork (.fork (leaf 68725987057693) (leaf 68725718556701)) (.fork (leaf 68725718491165) (leaf 9298167940976811344028))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9298167940976811278492) (.fork (leaf 9298154428528259072156) (leaf 9298167940976408625308))) (.fork (leaf 1826911) (.fork (leaf 69825498701855) (leaf 69825364451359)))) (.fork (.fork (leaf 69825364418591) (.fork (leaf 105784551419033653416149022) (leaf 105785658223678075989245982))) (.fork (leaf 123710025195735) (.fork (leaf 123710025195679) (leaf 123710025162911))))) (.fork (.fork (.fork (leaf 140202833862815) (.fork (leaf 122610245099679) (leaf 140202699612319))) (.fork (leaf 140202699579551) (.fork (leaf 9371954918371161194702) (leaf 1843297)))) (.fork (.fork (leaf 53332690018337) (.fork (leaf 53332689952801) (leaf 106390194929471084095471648))) (.fork (.fork (leaf 106390194929469984315408416) (leaf 141302345490649)) (.fork (leaf 8302034753247350751392) (leaf 133606166798563))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133606435234019) (.fork (leaf 133606032564387) (leaf 133606435250403))) (.fork (leaf 133606166782115) (.fork (leaf 8634112179769926238370) (leaf 57731139264549)))) (.fork (.fork (leaf 107598678076773038304280612) (.fork (leaf 107598678076771388835266596) (leaf 128108474425541))) (.fork (.fork (leaf 130307497681093) (leaf 130307497435301)) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))))) (.fork (.fork (.fork (leaf 8707908163813707907236) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076))) (.fork (leaf 9003074085041038983332) (.fork (leaf 57731273482311) (leaf 61029942616135)))) (.fork (.fork (leaf 131407277777095) (.fork (leaf 128108608413863) (leaf 131407143526599))) (.fork (.fork (leaf 127008828350631) (leaf 135805726941383)) (.fork (leaf 131407143297191) (leaf 135805189808295))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9076870068535266394278) (.fork (leaf 1908841) (leaf 66527500755045))) (.fork (leaf 66528037642343) (.fork (leaf 66527500738633) (leaf 66528037642313)))) (.fork (.fork (leaf 108807456308923179341512744) (.fork (leaf 136904835916005) (leaf 128108608659625))) (.fork (.fork (leaf 136904835915945) (leaf 132506789388457)) (.fork (leaf 136904835899593) (leaf 136904835899561))))) (.fork (.fork (.fork (leaf 128108474212521) (.fork (leaf 136905372803241) (leaf 136904835670185))) (.fork (leaf 9150666052579048063176) (.fork (leaf 61030211084363) (leaf 59930564976683)))) (.fork (.fork (leaf 61030076604459) (.fork (leaf 131407546245323) (leaf 130307900137643))) (.fork (.fork (leaf 131407411962059) (leaf 131407411765419)) (.fork (leaf 1941613) (leaf 68727060930667))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68726792478821) (.fork (leaf 68726792478765) (leaf 68727060930661))) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605)))) (.fork (.fork (leaf 68726792429645) (.fork (leaf 68726792429613) (leaf 68726792233005))) (.fork (.fork (leaf 110016382146554406048989228) (leaf 132507057873069)) (.fork (leaf 130307900350637) (leaf 132507057823917))))) (.fork (.fork (.fork (leaf 132507057627309) (.fork (leaf 130307497500845) (leaf 9298240007368016167084))) (.fork (leaf 9298240007368015970476) (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292)))) (.fork (.fork (leaf 1957999) (.fork (leaf 69826572574767) (leaf 69826438324271))) (.fork (.fork (leaf 69826438291503) (leaf 110620845065368920025317422)) (.fork (leaf 132507192058031) (leaf 140203907735727))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140203773485287) (.fork (leaf 140203773485231) (leaf 140203773452463))) (.fork (leaf 8855513644349823500462) (.fork (leaf 1974385) (leaf 62129856946281)))) (.fork (.fork (leaf 62129856946225) (.fork (leaf 62129856913457) (leaf 62129722695729))) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225898279995991998988336) (leaf 111225898279994892218925104))))) (.fork (.fork (.fork (leaf 141303419363565) (.fork (leaf 141303419363537) (leaf 141303419347177))) (.fork (leaf 141303419347153) (.fork (leaf 8892402629997261095088) (leaf 114)))) (.fork (.fork (leaf 242) (.fork (leaf 7986913395) (leaf 8255348851))) (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896979) (leaf 7986896947))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8255332451) (.fork (leaf 8255332403) (leaf 7718330419))) (.fork (leaf 7718199347) (.fork (leaf 916112505662633731795905560626) (leaf 16577896691)))) (.fork (.fork (leaf 16846332147) (.fork (leaf 16443662563) (leaf 16443662547))) (.fork (.fork (leaf 16443662515) (leaf 16577880291)) (.fork (leaf 16577880275) (leaf 16577880243))))) (.fork (.fork (.fork (leaf 16846315747) (.fork (leaf 16846315731) (leaf 16846315699))) (.fork (leaf 16309313747) (.fork (leaf 16309313715) (leaf 16309182643)))) (.fork (.fork (leaf 75566940623010503428030642) (.fork (leaf 2007157) (leaf 68727597867123))) (.fork (.fork (leaf 66528306159717) (leaf 66528306159701)) (.fork (leaf 66528306159669) (leaf 68727329415269))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68727329415253) (.fork (leaf 68727329415221) (leaf 64329148571701))) (.fork (leaf 64329148440629) (.fork (leaf 136905641320677) (leaf 136905641320661)))) (.fork (.fork (leaf 134706483732693) (.fork (leaf 2023543) (leaf 69827109511283))) (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 69826975260775) (leaf 69826975260759))))) (.fork (.fork (.fork (leaf 140204444672243) (.fork (leaf 136905775538407) (leaf 136905775538391))) (.fork (leaf 140204310421735) (.fork (leaf 140204310421719) (leaf 2039929)))) (.fork (.fork (leaf 66528440295513) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 141303956300009) (leaf 141303956299993))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141303956283625) (.fork (leaf 141303956283609) (leaf 141303956185305))) (.fork (leaf 9187586568371679461560) (.fork (leaf 2056315) (leaf 69827377979507)))) (.fork (.fork (leaf 68727732068459) (.fork (leaf 68727732068443) (leaf 68727732068411))) (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 67627683504187) (leaf 67627683373115))))) (.fork (.fork (.fork (leaf 140204578857195) (.fork (leaf 140204578857179) (leaf 140204578857147))) (.fork (leaf 138005018665147) (.fork (leaf 138005018534075) (leaf 114852675792889672658419772)))) (.fork (.fork (leaf 114852675792889672658288700) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 2089087)) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 115457138711704186097745982) (.fork (leaf 115457138711701987074490430) (leaf 141304358985967))) (.fork (leaf 141304358985951) (.fork (leaf 141304358985919) (leaf 141304358887647)))) (.fork (.fork (leaf 141304358887615) (.fork (leaf 141304358756543) (leaf 9408965512754617893054))) (.fork (leaf 2105473) (.fork (leaf 70927023841401) (leaf 70927023841393))))) (.fork (.fork (.fork (leaf 70927023841377) (.fork (leaf 70927023841345) (leaf 70927023808609))) (.fork (leaf 70927023808577) (.fork (leaf 70927023743041) (leaf 70927023611969)))) (.fork (.fork (leaf 70926889590897) (.fork (leaf 70926889590881) (leaf 70926889590849))) (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 70926889394241) (leaf 70926621089857))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70926620958785) (.fork (leaf 70926084087873) (leaf 141304358969585))) (.fork (leaf 141304358969569) (.fork (leaf 141304358904033) (leaf 141303956250849)))) (.fork (.fork (leaf 9482770506747171700928) (.fork (leaf 9482770506747171569856) (leaf 9482770506746634698944))) (.fork (.fork (leaf 9482761497348356702400) (leaf 3162371)) (.fork (leaf 3195139) (leaf 3227907))))) (.fork (.fork (.fork (leaf 3252619) (.fork (leaf 3260675) (leaf 3285391))) (.fork (leaf 3326211) (.fork (leaf 3350935) (leaf 3416479)))) (.fork (.fork (leaf 3449251) (.fork (leaf 3482023) (leaf 3514795))) (.fork (.fork (leaf 3547567) (leaf 3383707)) (.fork (leaf 3391773) (leaf 3490077))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3522845) (.fork (leaf 3178789) (leaf 3326251))) (.fork (leaf 3440941) (.fork (leaf 3457325) (leaf 3309873)))) (.fork (.fork (leaf 3375413) (.fork (leaf 3391797) (leaf 3424565))) (.fork (.fork (leaf 3473717) (leaf 3506485)) (.fork (leaf 3522869) (leaf 3359035))))) (.fork (.fork (.fork (leaf 3391803) (.fork (leaf 3440955) (leaf 3522875))) (.fork (leaf 3350935) (.fork (leaf 3375425) (leaf 3408193)))) (.fork (.fork (leaf 3440961) (.fork (leaf 3522881) (leaf 3547567))) (.fork (.fork (leaf 3162439) (leaf 3211591)) (.fork (leaf 3227975) (leaf 3260743))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3293511) (.fork (leaf 3342663) (leaf 3195211))) (.fork (leaf 3244363) (.fork (leaf 3293515) (leaf 3342667)))) (.fork (.fork (leaf 3277139) (.fork (leaf 3424597) (leaf 3490133))) (.fork (.fork (leaf 3178841) (leaf 3227993)) (.fork (leaf 3211615) (leaf 3244383))))) (.fork (.fork (.fork (leaf 3293535) (.fork (leaf 3318163) (leaf 3342687))) (.fork (leaf 3408225) (.fork (leaf 3490145) (leaf 3514795)))) (.fork (.fork (leaf 3424613) (.fork (leaf 3457381) (leaf 3178857))) (.fork (.fork (leaf 3228009) (leaf 3309929)) (.fork (leaf 3244397) (leaf 3309933))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3244399) (.fork (leaf 3285391) (leaf 3309935))) (.fork (leaf 3408241) (.fork (leaf 3457393) (leaf 3482023)))) (.fork (.fork (leaf 3359091) (.fork (leaf 3424627) (leaf 3252619))) (.fork (leaf 3375481) (.fork (leaf 3408249) (leaf 3424633))))) (.fork (.fork (.fork (leaf 3449251) (.fork (leaf 3539321) (leaf 3187075))) (.fork (leaf 3219847) (.fork (leaf 3375485) (leaf 3391869)))) (.fork (.fork (leaf 3416479) (.fork (leaf 3441021) (leaf 3473789))) (.fork (.fork (leaf 3506557) (leaf 3539325)) (.fork (leaf 3359103) (leaf 3383707))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3408255) (.fork (leaf 3539327) (leaf 67))) (.fork (leaf 195) (.fork (leaf 10200743943) (leaf 10201653272)))) (.fork (.fork (leaf 11275395112) (.fork (leaf 11678048302) (leaf 12214255623))) (.fork (.fork (leaf 12214919222) (leaf 15033491552)) (.fork (leaf 15301640199) (leaf 16107233392))))) (.fork (.fork (.fork (leaf 16912539772) (.fork (leaf 12214255627) (leaf 12214951990))) (.fork (leaf 15301640203) (.fork (leaf 16107266160) (leaf 16644137080)))) (.fork (.fork (leaf 83572547584016) (.fork (leaf 92368640737296) (leaf 94567664025616))) (.fork (.fork (leaf 95667175669776) (leaf 100065222246416)) (.fork (leaf 131951059927056) (leaf 95667712540696))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 100065759117336) (.fork (leaf 10201194520) (leaf 123155503644696))) (.fork (leaf 125354526933016) (.fork (leaf 131951596797976) (leaf 136349643374616)))) (.fork (.fork (leaf 138548666662936) (.fork (leaf 139648178307096) (leaf 92369580261406))) (.fork (.fork (leaf 100066161770526) (leaf 139648580960286)) (.fork (leaf 100066832859176) (leaf 95669054717996))))) (.fork (.fork (.fork (leaf 100067101294636) (.fork (leaf 125355869110316) (leaf 131952938975276))) (.fork (leaf 138550008840236) (.fork (leaf 139649520484396) (leaf 100067235512366)))) (.fork (.fork (leaf 116559910174766) (.fork (leaf 123156980039726) (leaf 125356003328046))) (.fork (.fork (leaf 131953073193006) (leaf 138550143057966)) (.fork (leaf 12214460470) (leaf 13893025846))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 116560447045686) (.fork (leaf 123157516910646) (leaf 125356540198966))) (.fork (leaf 131953610063926) (.fork (leaf 136351656640566) (leaf 138550679928886)))) (.fork (.fork (leaf 139650191573046) (.fork (leaf 17046683727) (leaf 123159530176596))) (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 139652204838996) (leaf 131956428636256))))) (.fork (.fork (.fork (leaf 136354475212896) (.fork (leaf 138553498501216) (leaf 139653010145376))) (.fork (leaf 131956697071716) (.fork (leaf 136354743648356) (leaf 138553766936676)))) (.fork (.fork (leaf 139653278580836) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 139654083887216) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 16] (by decide)),⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨(m.upC 0 1 [4, 8] (by decide)),⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩,⟨(m.upC 1 1 [0, 3, 17] (by decide)),⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩,⟨(m.upC 3 1 [1, 7, 11] (by decide)),⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)),⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)),⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.upC 7 0 [5, 23, 39] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [9, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 8 1 [9, 0, 24] (by decide)),⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩⟩,⟨(m.upC 8 1 [12, 0, 40] (by decide)),⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [8, 11, 25] (by decide)),⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)),⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩,⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 42] (by decide)),⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩⟩,⟨⟨(m.sepC 11 (by decide)),(m.upC 11 1 [10, 9, 27] (by decide))⟩,⟨(m.upC 11 1 [10, 3, 43] (by decide)),(m.upC 11 1 [9, 15, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 11 1 [15, 3, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩,⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩,⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),⟨(m.upC 13 0 [12, 15, 9] (by decide)),(m.upC 13 0 [12, 15, 45] (by decide))⟩⟩⟩,⟨⟨(m.upC 13 0 [12, 9, 5] (by decide)),⟨(m.upC 13 0 [12, 9, 45] (by decide)),(m.upC 13 0 [15, 9, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.sepC 14 (by decide)),⟨(m.upC 14 0 [15, 12, 46] (by decide)),(m.upC 14 1 [15, 12, 46] (by decide))⟩⟩,⟨(m.upC 14 1 [15, 10, 6] (by decide)),⟨(m.upC 14 1 [15, 10, 30] (by decide)),(m.upC 14 1 [15, 6, 46] (by decide))⟩⟩⟩,⟨⟨(m.upC 14 1 [15, 30, 46] (by decide)),⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩⟩,⟨(m.upC 14 1 [10, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [14, 7, 31] (by decide)),⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 7, 31] (by decide)),(m.upC 15 0 [13, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 31, 47] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 15 0 [7, 31, 47] (by decide)),⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩⟩,⟨(m.upC 15 1 [14, 7, 47] (by decide)),⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 1 [17, 18, 0] (by decide)),⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 0, 48] (by decide))⟩⟩,⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [21, 25, 1] (by decide)),⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩⟩,⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)),⟨(m.upC 17 1 [16, 19, 21] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 1] (by decide)),⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 50] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)),⟨(m.upC 19 1 [18, 17, 23] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩⟩,⟨(m.upC 19 1 [17, 23, 3] (by decide)),⟨(m.upC 19 1 [17, 23, 51] (by decide)),(m.upC 19 1 [17, 27, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 19 1 [17, 3, 51] (by decide)),⟨(m.upC 19 1 [23, 3, 51] (by decide)),(m.upC 19 1 [27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩,⟨(m.upC 20 0 [21, 22, 28] (by decide)),⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 0 [22, 28, 52] (by decide)),⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 52] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩,⟨(m.sepC 21 (by decide)),⟨(m.upC 21 0 [20, 23, 17] (by decide)),(m.upC 21 0 [20, 23, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 0 [20, 17, 5] (by decide)),⟨(m.upC 21 0 [20, 17, 53] (by decide)),(m.upC 21 0 [23, 17, 29] (by decide))⟩⟩,⟨⟨(m.upC 21 0 [23, 17, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [23, 17, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩,⟨(m.upC 22 0 [23, 20, 54] (by decide)),⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.upC 22 1 [23, 18, 30] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 1 [23, 18, 6] (by decide)),⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [23, 30, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 6, 54] (by decide)),(m.upC 22 1 [20, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩⟩,⟨(m.upC 23 0 [22, 31, 7] (by decide)),⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [21, 31, 55] (by decide)),⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩⟩,⟨(m.lowC 23 0 [22, 21, 19, 7, 55] (by decide)),⟨(m.upC 23 1 [22, 21, 19] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 19, 7] (by decide)),⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [21, 19, 7] (by decide))⟩⟩,⟨(m.upC 23 1 [21, 19, 55] (by decide)),⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))⟩⟩⟩,⟨⟨(m.sepC 24 (by decide)),⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 25 0 [24, 27, 9] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩,⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨(m.sepC 27 (by decide)),⟨(m.upC 27 0 [25, 31, 11] (by decide)),(m.upC 27 0 [25, 31, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 28 (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩,⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.upC 29 0 [28, 31, 25] (by decide)),(m.upC 29 0 [28, 31, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 29 0 [28, 31, 61] (by decide)),⟨(m.upC 29 0 [28, 25, 21] (by decide)),(m.upC 29 0 [28, 25, 13] (by decide))⟩⟩,⟨(m.upC 29 0 [28, 25, 61] (by decide)),⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [28, 13, 61] (by decide)),⟨(m.upC 29 0 [31, 25, 21] (by decide)),(m.upC 29 0 [31, 25, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [31, 25, 61] (by decide)),(m.upC 29 0 [31, 21, 13] (by decide))⟩,⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 0 [31, 13, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [25, 21, 13] (by decide)),⟨(m.upC 29 0 [25, 21, 61] (by decide)),(m.upC 29 0 [25, 13, 61] (by decide))⟩⟩,⟨(m.upC 29 0 [21, 13, 61] (by decide)),⟨(m.lowC 29 1 [28, 31, 25, 13, 61] (by decide)),(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))⟩⟩⟩,⟨⟨(m.sepC 30 (by decide)),⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 30 0 [28, 22, 62] (by decide)),⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩⟩,⟨(m.upC 30 1 [28, 14, 62] (by decide)),⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 31 0 [30, 23, 15] (by decide)),⟨(m.upC 31 0 [27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 37, 49] (by decide)),⟨(m.upC 33 1 [35, 37, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩,⟨(m.upC 33 1 [35, 41, 1] (by decide)),⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [37, 49, 1] (by decide)),⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [42, 50] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 34 1 [35, 50] (by decide)),⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩,⟨(m.upC 34 1 [50, 2] (by decide)),⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 0 [34, 39, 51] (by decide)),⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩,⟨(m.upC 36 0 [44, 52] (by decide)),⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [37, 52] (by decide)),⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)),⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩,⟨(m.upC 37 1 [36, 33, 5] (by decide)),⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩⟩,⟨⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩,⟨⟨(m.sepC 39 (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 35, 47] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩⟩,⟨(m.lowC 39 1 [38, 35, 47, 55, 7] (by decide)),⟨(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩,⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 0 [43, 40, 34] (by decide)),⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 41, 47] (by decide)),⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩,⟨(m.upC 43 0 [42, 59, 11] (by decide)),⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)),⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩⟩,⟨⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩⟩,⟨(m.upC 45 0 [44, 41, 61] (by decide)),⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 13] (by decide)),⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)),(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩⟩,⟨(m.sepC 46 (by decide)),⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩⟩,⟨(m.upC 46 1 [47, 44, 42] (by decide)),⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)),⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.sepC 47 (by decide))⟩⟩⟩,⟨⟨(m.upC 47 0 [46, 43, 15] (by decide)),⟨(m.upC 47 0 [46, 39, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 43, 63] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩,⟨(m.upC 48 1 [50, 56, 16] (by decide)),⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.upC 49 0 [48, 51, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 51, 33] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.upC 49 1 [53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),⟨(m.upC 50 0 [51, 48, 34] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [48, 34, 18] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩,⟨(m.upC 51 0 [50, 55, 59] (by decide)),⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩⟩,⟨⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)),⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩,⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)),⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩⟩,⟨(m.upC 53 0 [55, 49, 21] (by decide)),⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)),⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩,⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.sepC 54 (by decide)),⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 54 1 [52, 50, 62] (by decide)),⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 55 0 [54, 53, 23] (by decide)),⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.upC 55 0 [53, 51, 23] (by decide))⟩⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [54, 53, 63] (by decide)),⟨(m.upC 55 1 [54, 63, 39] (by decide)),(m.upC 55 1 [53, 51, 63] (by decide))⟩⟩,⟨(m.upC 55 1 [53, 63, 39] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩⟩,⟨⟨(m.pinC 56 1 (by decide)),⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 56 0 [60, 48] (by decide)),⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩,⟨(m.upC 56 0 [40, 24] (by decide)),⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 60] (by decide)),⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [60, 48] (by decide)),⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩,⟨(m.upC 56 1 [48, 40] (by decide)),⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩⟩,⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩,⟨(m.upC 57 0 [56, 41, 25] (by decide)),⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 62] (by decide)),⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩,⟨(m.upC 58 1 [56, 62, 50] (by decide)),⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.sepC 59 (by decide))⟩⟩⟩,⟨⟨(m.upC 59 0 [58, 51, 43] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.upC 59 1 [58, 63, 51] (by decide)),(m.upC 59 1 [58, 63, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 59 1 [57, 63, 51] (by decide)),⟨(m.upC 59 1 [57, 63, 43] (by decide)),(m.upC 59 1 [63, 51, 43] (by decide))⟩⟩,⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩,⟨(m.upC 60 1 [56, 52, 28] (by decide)),⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [63, 60, 54] (by decide))⟩⟩,⟨(m.upC 62 1 [63, 60, 46] (by decide)),⟨(m.upC 62 1 [63, 60, 30] (by decide)),(m.upC 62 1 [63, 54, 46] (by decide))⟩⟩⟩,⟨⟨(m.upC 62 1 [63, 54, 30] (by decide)),⟨(m.upC 62 1 [63, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩,⟨(m.sepC 63 (by decide)),⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)),⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩,⟨(m.upC 63 0 [62, 59, 31] (by decide)),⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 55] (by decide)),⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [61, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.upC 63 0 [59, 47, 31] (by decide)),⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.upC 63 1 [62, 59, 55] (by decide))⟩⟩,⟨(m.upC 63 1 [62, 59, 47] (by decide)),⟨(m.upC 63 1 [62, 55, 47] (by decide)),(m.upC 63 1 [59, 55, 47] (by decide))⟩⟩⟩,⟨⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)),⟨(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide)),(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))⟩⟩,⟨⟨(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 2 (by decide)),⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨(m.bitC 0 5 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨(m.conC 8 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 13 1 (by decide)),(m.bitC 13 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 13 5 (by decide)),⟨(m.bitC 17 0 (by decide)),(m.bitC 20 5 (by decide))⟩⟩,⟨(m.bitC 21 2 (by decide)),⟨(m.bitC 21 3 (by decide)),(m.bitC 23 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 25 0 (by decide)),⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩,⟨⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩,⟨(m.bitC 25 5 (by decide)),(m.bitC 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 28 1 (by decide)),⟨(m.bitC 28 2 (by decide)),(m.bitC 28 5 (by decide))⟩⟩,⟨(m.conC 5 (by decide)),⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 31 2 (by decide)),⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 34 4 (by decide)),⟨(m.bitC 34 5 (by decide)),(m.bitC 36 1 (by decide))⟩⟩,⟨(m.bitC 36 2 (by decide)),⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 40 3 (by decide)),⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩⟩,⟨⟨(m.bitC 43 0 (by decide)),(m.bitC 43 2 (by decide))⟩,⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 46 4 (by decide)),⟨(m.conC 4 (by decide)),(m.bitC 46 5 (by decide))⟩⟩,⟨(m.bitC 47 1 (by decide)),⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩⟩,⟨⟨(m.bitC 49 2 (by decide)),⟨(m.bitC 49 3 (by decide)),(m.bitC 51 0 (by decide))⟩⟩,⟨⟨(m.bitC 51 2 (by decide)),(m.bitC 51 4 (by decide))⟩,⟨(m.bitC 53 2 (by decide)),(m.bitC 53 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 54 2 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 54 4 (by decide))⟩⟩,⟨(m.bitC 55 1 (by decide)),⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩⟩,⟨⟨(m.bitC 56 0 (by decide)),⟨(m.bitC 56 2 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨(m.bitC 59 0 (by decide)),⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 8 (by decide)),⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨(m.conC 1 (by decide)),⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩⟩,⟨⟨(m.conC 7 (by decide)),⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩,⟨⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.bitC 62 1 (by decide)),⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩,⟨(m.unitC 32 1 (by decide)),⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 19 0 (by decide)),⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 26 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩,⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 61 0 (by decide)),⟨(m.pairC 4 0 26 0 (by decide)),(m.pairC 4 1 26 0 (by decide))⟩⟩,⟨(m.pairC 4 0 49 0 (by decide)),⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 11 0 (by decide)),⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 7 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 26 0 (by decide))⟩,⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 11 0 26 0 (by decide)),⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩,⟨(m.pairC 11 0 49 0 (by decide)),⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 61 0 (by decide)),⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 26 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩,⟨(m.pairC 19 0 26 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 26 0 (by decide)),⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩⟩,⟨(m.pairC 21 0 61 0 (by decide)),⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 41 0 (by decide)),⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩,⟨(m.pairC 26 0 38 0 (by decide)),(m.pairC 26 0 38 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 26 0 41 0 (by decide)),⟨(m.pairC 26 0 47 0 (by decide)),(m.pairC 26 0 49 0 (by decide))⟩⟩,⟨(m.pairC 26 0 55 0 (by decide)),⟨(m.pairC 26 0 59 0 (by decide)),(m.pairC 26 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 26 0 62 0 (by decide)),⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩,⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 59 0 (by decide)),⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩⟩,⟨(m.pairC 49 0 55 0 (by decide)),⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 62 0 (by decide)),⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,327691245096971,362875617185804,327692318838798,362876690927631,433245435105296,362878838411281,433247582588946,433251877556243,59379265671188,182524567982101,332092513292310,340888606314519,393665164447768,464033908625433,393666775060506,464035519238171,94567933251612,367281180872733,376077273894942,499222576205855,27651706912,62015180834,62015639587,57718050852,62013018149,230917039886375,230919187501096,230921334984745,459649822396458,477244156055597,28725579822,398961164933269543421546544,58794086449,63089053746,55033827379,63089512500,63086891061,34536232497912903700535,239718501879864,521224621297721,459650894303290,521223547293755,450852653797436,521227842523197,521223545458750,25503961152,29798928450,408630210234900743977504835,32174977212080062009412,195736426352709,208931102888006,477245766996039,543217001664584,477245765029961,208932176760906,204533591281739,208931637792844,490440978436173,34536448719079703908430,230925093933135,244119770468432,525629111111761,512434432610386,525628574109779,508035312357460,543222907768917,525628572143702,543220758188119,244120844341336,239722258862169,244120305373274,525630184984667,521231599505500,525629647851613,525629646016606,31947657311,33021399136,31408623713,33021464674,31946543203,31945494628,33020809317,33019236454,26576785511,22281818216,3664450022650534889795930886249,66311589994,67385331819,65774129260,65773604973,65772556398,66311000175,66310475888,66309427313,67384742002,67384217715,67383169140,60941766773,60940718198,56645750903,302267762492004626020765816,274910391472249,266113224183930,266113223659643,266113222611068,274909317206141,274909316681854,274909315633279,257312834621568,257308539654273,547622564827266,547622564302979,538822176313476,279308438048901,266113761120390,266113760596103,279307900653704,279307900129417,560817778692234,547623101763723,547623101239436,560817241297037,560817240772750,279309511921807,274910928015504,274910927491217,274910926442642,279308974002323,279308972953748,270508584964245,270504289996950,560818315169943,560818314645656,560818313597081,552017925607578,552013630640283,379611858025047785011482781,3723878398533908715133967536287,33945864616760112255138,295012731564574974149791908,25962752021863400147132925538177189,311907879299243541086212263,23909610725211147210920,36780085418,38390698156,40538181806,44833149104,37853958322,38390829236,41612054710,45907022008,129756600832185,116561923903674,116561923379387,411265404080316,411265403556029,31289353326164871090366,394124871286943072905269439,33945864629959086248128,472847183614145,481643276636354,468448598134979,481643813507268,472846644646085,481642737668294,508035851194567,516831944216776,503637265715401,516832481087690,508035312226507,2525699939344351588937154498764,25962752079892577304348280902127822,25962752060549764262585005237047504,25962752079897299832976133247766738,110874169557,86178107606,220047817025446136090661079,37635807919851809476825,2079954478262363281442927644892,111947714781,111947911393,110876397795,1399406601705811616492400286812954677154024,20203726429766389912307142815322350,114094936303,473913975381508598435877107,494455678061052546466844917,2297839181240535331792960917750,23041778044314926414897535674814712,2367220645020199975997378334969,295012731600610359648588027,2139382855178826834701491671292,2436553755900015486631912182013,113021456638,116241895680,116243075332,301056917940763964056211718,24989077512599129068293972283920647,36750364204313750999308,461828554846805749273661710,85080409585223917500413821525277937935,278084965896596592349352209,2228553225847193157073919119635,20203726420095426365493659035701527,85080896343200216257398988732896514332,102286266654,113023684895,102284235040,102284431649,3773395991840173693419877044514,696981374102783336584288512231770890440995,2466273990020326973536880857381,696979375635865440794415236090395668844840,66464969889521584183671066191439466796,83086161844304760700203810415336296751,478750269027835068952154416,484784271504135513069195570,3819501137640591670,3773396000105323967912179667255,2198811231504886504404969623864,113022505273,3783299521305122794240196153658,20203548093857361500525246817014079,2466236504464184582819367489857,67797605706495997883648211980384342342,102283776327,680645826161727554313344698854611398824265,3723877189608053071708579172683,461828407236833154376339790,3763492480381354750471275680081,10304702164991478401066422056653138,301056475002715806500065620,3050424501049752422387882791253,3773395998924588214412358717784,37192671763905632932186,111950074203,4129922732009881355041239863644,102284038494,3773381483992414502928971338079,4169529558678970041954773569892,3723878399419406515654096589157,10385831768338971542009828030419303,696982703330274003277621201394617241899368,297430878405763610013012331,3773381483992360453135567819117,1733320387077744297390018793838,696981374102783336584288512231770889916784,26043228021892487421968038046601591,3763492480381408740881655828858,37192960000856571285885,37488324078818037895554,3050406367162458202950262493572,37193104116044647141769,25475914766626949163754738743677323,30830530399284500837764638853992844,308312391481982579375968653,301058836456188620449812879,3773395991840173693417729036688,70456386216624323759461067773664432532,111946928533,372358007887384040822149527,115170382232,461828554846790351815905690,3050356800613450082208637424029,30830520495764186554687255288385951,1938453072505124126963317885601132298506657,479948568225676996370370979,30506011848043778176238361639555492,101210689957,479958604479581744309408167,70457359891139638563532955323616924074,696975387951878086046353748768250269405611,696982703006230821012279327862065770959276,116242682285,3773381483992360453135567294894,696982703574227489305465605738508566008241,30830530399284500837764636974944691,114097164724,37635771961429442105783,195868859424670205243167160,116242878906,30830530399284500837764638585557435,3109858930269051490465220039101,3763492480676610742045980365246,102283252159,3773352469772257303686535320000,115169989057,84567298499,379621450313938518376616388,85080734083956028483959120700346536390,77103986340849304360926141043612717513,25962752021863695313052498836361674,25962752060549764298615999131324875,25962752060549764298616000473764301,253892933046530587658666959617190629838,102821302735,696979375635865440794415236090395400507857,30911659965154702896478035426972118,3763492480381408725488492253655,2466271570988042082564615311832,25962752089563983969367094224261594,3763492480381300654490599133659,3763492480381300654491941310940,25962752096817538850997489246409182,3763492480381408776077034000863,67798417171261757632956485501488140771,2812779912781391136855169569252,3050424501787622185336264856037,2476177510334501825987165655526,461828554846790343225610727,249922448552422044946299815446302036459,372366714822651027402133996,5397335743342004957008384139956039195459457517,25962752021863695313052503131984366,34831632655246777520624,1328621887211119427156409740855590621221364,25475944477188039748974511996178933,3050424501049698372594478256631,696981373615926283982748220930853237166585,18824344290380910050531342291866108,297428516934256594264887806,3773395991840173693419876520447]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 664782070854610006671824820137131689683907124144885888107815895204819352862423910549028426553461372568291894033827677464503636691573710342423426050086090589108388103416525895815482258994233752622072231224604124753256374273012715039356507487450014303276824934097205703562712773624785441327782618837369358736328812460102192568226819846119193670102898112351269837509093689035635187742531574299152479463048851630458019584595623106740907962258848200068218981661335674704394717109107738653615262991409975598096532590181239463911140392265202088770621768532094123057002751709327722109720189514645862494950579210729111689028840176855270703015580489511667563068572761100426485799507078831505511208409621265397653394389396810856567634841896020544926575938690244970421633780593872334579001239737352836069451924968058659542808115885826259639437930090813466917913020708331458218235246743139165488668214227160073615674112332706059380207932736473285346289083858309934361725226293080385580791514073393624222221257357038697690325348619337244749636748221004240150012868330470607752964503779897476066006432882867549017127206053426153818510403669656110126177257640515119503636768830520921957234377718531491434967506370213609353337707533332262967227527634131115655742793696804702097178288268597952196543939152864507897773022946392345557330283887296501330937009512939006421431231071327995910741410596428115847547261977581871862999934049477119558219096275829453531264575353377626832693333716199546784742205561891303030894066085424039147332330034158255121084939703731125806424889184584277738673377640684871431224141670375177197387667253491826163835316456421169425665953566666159848522931112438102381395798096068799946968583032416185708856153046187643962096175039760157374270493014446688567040108103391546186561431936876284991121875620456867208155176042667686892121327694323779327111634834763398879997605391608907755356088388643819082303169244284679409259386126969511670481881265056765804755020739734616552984219690264921419606401893004253507228810569812339672753841156068315291142421749997975595715499165559352250593318359379134602694359043529623305930753409861000983132881633558632093692643184189554789266954794851365130442376769927665976001409683216965110183852538168046757371347881290966168552472113083192765620089869938377486160393306207324122435701001604025070115911225620334229180847394335675454857735188854363283791626418129608654457627960810935094881043188804557587783239770923187625407626571203310982406758339766748833854457192198376054602621225215646360902512778419063254836963816861287040719567654099608345101013648516456105068173593835920928657537342490943708277379960366508456133333788365376316617167673610978769683981937513862343122874526249000809239760624137751878817877992287163831601224670627267115638072803039093328734805098831627014734847124520693214363704831313305741735182233133708835177931702173808100885543503721210687867965631525451853122228349508476711449073211699854463162103741633869179924424115083871571913740556062641877643853703677748920458798196203627977497260275547267753501538283536222680935604158148946416621032030040536470501232990220406846769824530033277506274763210338373373241325986678433979623449309707565018987361508482600251801420394998222258558127539107363390839037700681777568921411180918178641792731529588016017188591680916989452541984427832797011871417663466408414700828644474350099380923163716141610371339154329477707813820078740159396168275854732235478569387768566695928956015248300297746980383265013703053474397743600776773976218665957177687244425728247005713887853605909125025328389513043629806597520956456544764010676331155137566632119292873498032549992236919492116661070529879494861659316399151172709601199815766511513894669928073031680269583788996474360738223214781705968641997657950155265019626353908285517660892957570199659415547074154389040185793731820616256992595241632375236174806059033691529520765426343683588609257181136115731010878309368993030858951185084411403212682160786118409084819932909352448798650570777904662348588898773335676723398991986199803213940025793498271580298840512822298052588777938901022256837162969709524328370678222727482721358340081452113014783579303112495309002408591532151014402)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [696981374102783355927101626065837685215744,83086648750900355681845256572353122818,301057360662648111433388550,489630011036498777707057673,3723878399124258614864468775436,30992789678531565876407676504609303,454574999821002989960434201,37192743583977506771483,3783299521304906568672933286431,26043881735241000870702729293337126,696982703574108634964908876707067675546152,35420667275173707649581,26861378024972473799215,20284846164662158320711406885868082,307094017812561587560485427,83086161844304760257265753474571833910,288967363785980987213877816,32321614270791040504381,3763492480381300700669818606142,34240472037204135481920,470287197922664710911758915,459410703171527897864081989,25962752021863695313052498836492870,2466254643221815541284275425863,2377115705658083175946608382537,2377133843235266642089476821578,301058983453612274676863563,308312538371300049725100620,278084522940498861035819597,2377115705658155273133265457742,2466258271770738340771894334031,2515764992124405432542895477328,165508926833421732786124002043874710097,2278072040624486938961631711826,3763492480381408751883483222612,30108185147923100734037,32174472685761461817942,33945288098829181194839,34535655962384952005210,442483380261475680100225627,423142632894712303955415644,423138205676134613663027805,20203726411630140876307549545763423,1257898213499540007081870234210,1267801729533547841065361478243,3763492480381408787059264885348,3763491271455481050856539722341,3783298311641415378067088446054,3109856503562975099229216084583,35049271596843900279592537636475496,493256788495342665231176297,493257378863210619048628842,483583611051007752809288299,4090301396164705704361229619821,113023029870,475112864947218479671546480,475123491568991181428036210,106580185715,106580710004,484794307758040261008233078,108727865975,489630601404366731524510329,282920816586825333967884923,282920816586825330209788540,282920816586825338262852221,282920816586825332894143102,282920816586825340410335871,2456355958758781290726582588033,30255578934535570723458,34682797512225863111299,26861594193359493862022,301056326636048318546350728,170826001184781784651494544570828133003,35420883269812655395469,307094017812561588903416462,2080038451905889861829583647234448985887376,166173459780896683451945461498086232721,278084522940498869894189714,11374741344232656209194801026655478849048613524,2436534410725430145565474787989,2525695107773648276458404778646,34240472021809630515866,2317670402009041363447322448539,212695952162173332051800077193016939164,20447046011897116604632826269274782,34240327906621554660000,3763492480381300689674971222689,37192960029468036305571,167502525477800362327216208234809528998,155537688445777277236316439441303081640,696981374102832883205835612903788915724972,2347406355559875410397355840175,2416739461273719753907621892786,27156778182317086839476,268409573888093161519682230,2545499734240176183113789084344,162184639830051325739460439622682809017,308313128739168002200244923,1388516236492808304884934251011050584085183,308312391481982578569745088,264782796933714012697236162,308303831273901288814613187,2416739461273719729718365950661,1388516236492808267406315291435916861313736,2238410805652363463629657445065,1388519560130853821529954436256943968490186,166173297343346817027320409715485774539,696981374102783355927101626065837685740236,308312391481967185406956237,2545509405499051036976123712207,277154422952952319775224271699651990227,3060342538067312729345789694676,77103986340849304360926145442464535253,3050424506805154587783772377817,2387020430027524740010880537306,3842681951956134581177951195868,10385851615280202687426567234556639,3763492480381300674281539539682,24989077562165678022353925388538595,10385831797359241744817104956592869,95841587942,3109858921414632362678089487079,37191734672094974874345,3050424501049698372588841571051,26043881727981984815934859117728497,1125473186273193690495435806302118689965776031868654328,117291216067217618419757989511375169434893341102861,2307797108824745428883355669263,27585275530803593029029814809531154,17039446328262478808135854632444340951551972115,295012731672674566862410517,2436538037945628872629344211735,1328615238961551985239942905657546675786520,297428516934256610371113753,144902403789428975968465208993814090544,15173045020098098819350955460072243,36455018197933184127797,285340734711792596531974966,277154422952952319775224271699652514638,2159214076980512723448901604175,35126023839124121129811,32764840562511371801432,696982703574217583366856150860193460917081,20690504250582622887026122622178138,46773628212527706754082531005969578700744889144156,20447154954256206821151155791467360,34978918342278345528162,291386101481428528154743654,1372184672503469469728330842999769879417703,23041728512206245164304390127391593,2812770241374834219821772182384,10225193418219527299371861103900852836386578946086748230533,28042438110221288936327,1350394638698753890551278301098552587326346,507767735956113064852329355,27156489905753658495886,3060342529211758617482721498000,25962752021863400093072132722430865,272040040677724198036312978,35420883505112438838166,25385314167316786221976,17363723544839014147705009826632601,45676966728519847455252540986664868638207768662941,37192905966481298559903,85080734133492979066594167933251490728,166172729079313701009882182610144007081,2416720116099134423836301366186,2297859734160186512993977930667,24339961226686310250395827815453612,3060338901991577922423774581677,3050424501049752422387882267566,696981373615817302942164531988236096934832,304684728399169200084915123,2270449032992933821782380903406934020232124,2287990063768852693607158780862,35421784130496021435328,301058541308287839143498690,691536856231969060364920366684918390985668,85080734143402544010713867017989526473,273244834714925284021343178,3763492480676610735434146157515,3050424501049698372593137062861,4050661917871631396599383659471,3050424501049698372587767829456,18243686561005654557808087485114705637470835669,388084079850297963568534486,37193104124837518545880,3763488853161210035830299431898,2278081712621339666353735013339,17525824341162468728607610947965918,261155133526676654541411296,222466703393909317098968034,20203587747834056051599560899498979,1252378029524269171689478568409107367924711,23909772878988867474408,34241282748907394601962,3763492480381408725489834431467,3723877189608053051911195857901,2227012519653604516969650643044061765899246,85080895838114635599865756829499790320,33059303711606328693746,24989127097901136677734560738087923,301058836456188616423281652,85080896432393560500852723380489982965,3763491271455481086042254513144,3050435381382074904257051628537,2466267935355065087440246281211,301058097721653175725036540,15416473566350056220896346438571007]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 577171893596671990507190380200760871443943408684159889667714902980297046652846921853518468480227507125115687363850095639664782367321529388553137425580193777554966663550256044566660324033808788228056347755650675401177767010624212785628724512377830865975774479963967844159485600226965952870111168759573338581543264047500308809906948988946671230745418920829106282446686960401771013215779409047807703785640659704637740017054455313069544254212996080168211404126746863690366985565785840499260784340384388854648143345047085785457878714069660842171498032238443553381293454185483130398150954917863386601854315090825385188798983926655044467586556632541225078898111957686291536263988623584368380553638697509953809980377115281933864280673123552516336742267689563770240304948150708519165452151928285832560306010620588106114037409643638193151818398488745490775738839790331870871286053409784194600897715008750841357845599707701820522370886213173492224097016176227673442444677609931540568853313744320455547191981644171552865623884104624320660022668891070849002325528444967988678421677155220188503660589289224252939919940640730326397218419658426525515902666714152462278703546942698091722165578886744670544965736139507875328391834947662826192119748683635617242021934675805724975830829117331743115448178855671041404177514202906124071595961043634291179208150387950993225407066022906988863441466739353411026903122541144175163015069634178693117429292552060398920615136210254284019634829748866397488837090618142663036478187990192703319835965893841716157231922454894649882166602173715730690107666657317045552544451594928780416753692628171673716365878448615333047454223876625307128913328154519187911192061949264141727606700820969302772784366490835903816658300125519602297293953808751262211416100930967747962096247522826862553470657905515062466328701636392418770988727959433803772687030045193161146712437961040918586867790981380187144619028648207589638032347917031969574403560828422152747633247601743934540866757092329660957033061395152373095866616952664815258799032673107017226888358107851705501099356619930002185479991412618876597502799548408181438847734838287444403844564575841035493107733667460069254133608810791083644342505569385254374556166861219855209383916820268450368477929106777202014539640486643194408760974242954101045769710828901525468808357957914425658387208674276816741687022672880397864397423874719193801990976350757750067058209418097642659258019724764543684631348591349924835649143111176845123176458375566118889853670603205522435065338184950417140857127709235889696172457328433234479047702700576544466969775737919095440127963525503425788807987007003636190930065403498239467057779684839822501811980862997493125561499408378109836378264514934859342450852271423029229007925965636327543745889723310695565700678819662310772939940344558071562846685443214861232653486366150972931735530393984304101443731837629172108341746894007332696685820943161890119942807210167805278784824415881312469679447179653401727755902314162038522250560575333294482303865294708912775307805445744403917691372626790260452521884423375762722081604258482611038817055309165837443997344777609018487673664346205904893709623956430844153986140770187214955108901519781818059830610625261314619934950528579012299976706278634997282894490736376555607031122081789495317894117231268351125330198767708922183041335695657040826536447407321707900810149946773486133019432533183591426256713510698296599795067858535583501653132744833750270096435250748547704403922472562008274046118930948003858694559690493843478487582465878859352944975306895059082738693927384479122639165336006288721835462497149047378148894803333957489870219362148329422658265222853130345094257480317773460603021718709355366644624230656426207056606817467761695271685877)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2515764992124333304572865614851,25962752060549764298615998326019077,1802636566058884298466207142919,2416735833167915194939288622090,3050406367162404153156858975244,1355848464654430051047491001437534964880397,1355848464654430051047195619345174988788750,1339504275433248199851735054784036905620495,1339509593156626763700139595885861079290896,3050387024349290319090063152146,301058097577487400984384532,116986019511631773278714811225905173526,28558890586300848794977315641627671,2297892374567020304221400699930,2476149696628070683185024570396,238184952586128548187149341,25962742176372263129407868882031649,188755243625473333767035448267299755042,2466258269556552562587142394920,20203389670174215473067801991386156,165508034338014074766343396832508056624,302267762492004611255800881,256318840042486368486102067,85080490189924980418096507144166085684,1252388663185748384757096466343256909354038,299840464462113288698369080,3723878398533872664338930373692,4120019202840080170391631303742,1355848464654271575379649358963465453769791,1328614575402279006253150736233630898263104,256319134469677043489346628,33060384707474399073350,20690533973231791058770271480026184,3763492480380742148762907874378,36601078573765005841484,2268149173217337386396398392397,308312391481989175639512142,3723878398533818590357076350034,25962752021863400093072132722693203,36602663981589582615637,37192960029470452225114,2297888753102746234897924625500,37488323869908681135197,37488324131594596029536,37635645810052944598113,36750039923142027220069,459410703171512495842432102,459410555597586292834473063,372357417537512892522468456,272040041236183747312161897,459410703171527889005483116,2268178192159897108293098443888,1267801730861713414372449490033,169496610751428861677513005044418155634,3367343204443599790203704841331,2812711000024906160493820417142,33832327020622881016240913838642295,85080896363065285472934564519535350904,85080734143412215417198796830121137274,84416120006802767036113277992681084027,277154422972770233947747054236986676348,85080734083962073113039159651401110653,169496854308714830139764693340192052350,3179183572322485750752964514947,2466238922018766147526603740295,211586961295173613380834440,276871612173775768615228554,3773363350105066233696604525707,152215024054979786428379208037089088654,2139417916241367092773257385107,90988870247249385750206958314161521709146143659158,37488324114002409985198,9902565447515928530376790360522188811409233080,284121477454383237738665147,1355827192138223946217201329920690393650399,10304702164991035156725125017769199,11463955200101893737664966387939217133145953526,25962752021863695295038106232689912,379621450422038109479048444,35420883443539787683072,372367009952535204732900610,1328615239042711351140453911053955111785733,2525695107773648283055474545926,2525695110135119790055116444935,3050435381382074904257051104531,3763488852275622205095306237204,30911541116865416832086569659438357,3763492480381246611295070229782,165508034357877941549583518699970303255,3367308141019678070733075485978,25962752096817538851017276697384221,3050424501787622185336264332575,220050179631829449866515745,290169058301530614695236899,10705577402895227051768684609425225842033366308,1355837825962190206199009939042497847825701,2515714207644918164731111085351,84416120086088964778120943507185505588,85080896432393562271902303833058972983,11107110607826284781972492632403824340811584826,18498547963760391418614599689311548,2297839181240535336186712069437,10385851605610567035968202602878271,11106936357996330567418567292854286210001737027,275660766541468859902039364,696982703574168036743981425095202143475014,74445774203719413442108641271005517127,151133585647605209121985864,85080896392756504340539633194451146069,3763488853161210035821708481878,85080895838114635599865763428180497752,4278471909355921905637561996634,147559723966075511068668442934997882203,126291426917164452625350996674257556828,11107110618461406980922778351016052035765867871,85078462147038647871397899326131705191,3723878398533872686337485444457,9991888207700448399218985484857600946503325035,85080895838117053451504992681966081391,3109815400085126236027799639409,3050387024349236269293706843507,2525695107773648283055474644340,9220037974896929349874073808714305998452962096979770479989,28559782038533991316110324117017975,990970050079479301606182272353051282118008,3892303515982011415768521119097,3971531678496275753362065069434,4040856328371111521696307942779,3922014084599715015305992017276,4011145767428262395098728961405,3892303523656865888708413035902,4050759841010540090955609019775,3931917597239143584565293094272,117293624564038594865243353736618681809214780937601,10225355049705130639999141825683183863172036679216069285250,66503900316494896149832276247639417493702559602051,18243686604871395363286530539244170796186408324,990972708859989429932058085208844562208134,33183824674380810056619835095455111,18243686604871395769335699423293316441055630729,990972709833663945243910389796644459845004,3922014087108256032145767339405,4463010184562090264530655634901733191157108229984586241422,8118162779814186455793959035149340271391741328,56377825827973983311249,33102090922442304257551995165152658,1388477019642077752463976083285665977669011,18093989320935847619412965905241493,285334240503053924632270230,8118130106725354925127406955185882530178078103,25962752079892577376419072032871832,271841891267060931991415077343540221338,32765309057824266589596,2139417916241204947792704411037,14273467925026873834339537360061035057260271007,220045751854805405780186528,290169057761098659410777505,1399406600569778735950142504601924283340198,1355847134452383355392754045316363611477416,1677032477971102515433629761863673190094251,1355839819641795859770594432198291574429103,139581524783784684239481592463205693304105633355190,1822439979614915722181572040120,4040782583748739252703300097466,32210268956585868438139043085227455,1682441102953482770619957652218176937104839,1312287666956180285571575074831736946496968,2466234084398918037122417464778,220050178208687570913269195,31879288760580645819853,93912720999234713498951404651031084422859342747086,769333010425730772983409906901248267157778990248138192,220046931581717402550441425,296219591114641966700991955,34015634608917775286599965627023751059436017162414047975340388834481477082,93181256594859127388064289529272983831020438230495,422945295297502810477948066309458324620360583471661735032585459195,5575817906910601542046142820508365289637418492,5068769480967826802336833558879939852863908612689505991780173539907071]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1715750298610359887849843101814435921347711610230540780140974252296888707416937930500113054796660370969511050704477416344420961567190423286744905833334321232501799944961636176649738122730660314581056963283460701502230616362834516530345188067275502046414346904670346852781088751631984781348546683842296943184387518273003741074119036254959173964452825695974329894648827548492095707361401184783720455181502333155196946847507242245285757751653925950760930418700371176099669532071280385344433643537024690939000564145308686836221767528746149775985302203835710528925946188938798747271326449941576061435790072963430951518564343412152478115027212194306155304436999612267632596824129752942660125311884236400620052249166371609131702899425142973084801921400600187999589621071944762472718205482753242966100952344955143825626157357630989558070368248095807806648295997378473134112146706181517403369876318332842968002995870348528920205112774685636372099609733038925892424918434366040695578722566178672468997907842600138896268128496918427267984158242609049916688556347948700372486291838464975928354743355330247395433843448506471548957222458365248762017179982537887697412052468627964063311456374197501395068848426098442962393242243690138570927679517346277404415743361770515492100627918831708125187536246495993090062919780345413600055825651099720941139850609102862404561745061646765127895259282097876635209744394294849869116500921176076419658725594795960650278420463608845734414505914490459717269146795839663731463102841884000098400183610861135020342475393079821900027211342657418398653400613917794605428053123268213839564519989740394026376624070034212697581661577299869448742142905974640773819858240671689959468079277668184102400329276125400803954941096559922918724891763120998952376337227267279000838724337222837099770114973868849315928801086856881194030235916969442119988604776860892153384014860900879255923011189210477975520247732844118289252766296229295601744628497019072912255836822439424089055117289827556378586188723042125231246746186086587564593400106917461750346247680282451988099568419468549031830088572305192536296214128405333452429425671584001222915444636718933731265885233665861223513962629600662424072808957017754501734570979087352367849202096193685890465761644261454531800632504419819877334919918215853751965446643155396103855897152096607310787282775352495700389982863085365936553167836429111151064745107653871500186098941886022619776900621450631298229234898610084874306265377236406190339044263116047926629411781736941101775667005651397641592166651721807636629615613361659799889839315084136076452527991968117607385817069963283891465602640155679663239213150501425241590453470643049333154379152387643586507464934175616184707049228952176623860433842266655950041998669817820919580570565386561935371034716273011691823646878473965453161392263797089236951592339533676903859859414062719447931623691525592299806963104339739778001881013476021760262917753153479002438149491917621941098457396108067933292314685021307566647554978225570077058080740664774042327533768989511700607287605964412543893656544534030786749480982983560581560072028939958240520602863602064229664884034253897660946533253955551881681462955798578662440610718136771580814468747584694038727584794103849817206631591611008314723598688379703086615342941933176583751931225064677734542443154245407089270746921775951511913771100891488420978489309609843505562831528474996842511802217738109172200816464783096940145798953089361136554809204988095615683177523853668255565818526226197155353280789433468442656361100735411902395853046649256530436887890579494729850250137912820930046026990002779837047372986587717978474073139724308)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [11463971551604790058553810532699351082895119898,25962752079892577376412467714364955,299840462894860618373436957,1208826539343171935518875293334841816454687,1176138163821693150314909215329537826166304,696981374102753636903678039636835883292195,301057360662522765765613092,10385831759876343176705040727316024,8118151892106699217890169657565482743933113923,66506085941980825554967868049206351235571856709190,696981374102753636903678039636835883816589,308312833789489383155111566,85080733895756500629881883407323928230,1822452069758609631605758138027,422945898487891366749383531906849298340004591272819978116111701713,3763488853161210035821440046806,8118418699406124719833100062183251111913985754,25962752060549764262578406019602139,1034579368331855534931004816516127762618081,11107099728096193977638983115798058006973454051,20203726354804133578029102169528036,2466234086612545340366073206501,20852832871399801869550632661980905,30830530399284500387288126004827886,10437957562171061601983146912015370733758387952,20203617472902108736125902931039988,1355805923841165140100334134932865306793748,93912720819558977056650932482239928771972537521993,418006370164061991665868854929040024570638710480551876738378110829,4314014412038590682377512012286312645048568271891719680268339508057967,422945295665433442776084781728663036938653577331949597175378253730,85080734143368687593267697174912047015,3773381483992306403339210987432,85080733776914257448889284761886824362,1252388663348235449807536015279757454940076,1252380687980260733058300898848656166950830,2069085621009909248112654954242737271904178,2069085621009909248112654846033200644265907,1248212286340958330078020242392966780172367757081515958,3783299521305122723869572929464,10323434764320547761074267424929065435664035064433277605837,696982703574168042788610523161748531222479,86981701373993443403274749699956046279710017430986003532191709,4463001200347533046147302429407809510838138524631730165729,7552682825338180744420176121087951400423054097827257063396,3763492480381156550302202992613,4463010184562090264529326325746596881735352323499324807142,75533640762998977792755095543711780386970707405515278711461865,83082023777144995233395787315955767278,36560979437936129340387350537876065117849158392203407818430447,90520600643421264795455239911611223008242229514656017916163550814529783146076943354632191]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 2181550873378586694697224524265018269378364129644155748381386253928727373989924658414508041136967779995845431177114096328128545009343732968305927229865715444643731605918007755549025650349269809703473421497643993563554086650117761002758197850594284685981148473669591461674323742587391424313153292325843428195845852959375611614670089274302415945530504583731050632796685418326310049008843865754573507984777180602717488274047931457212873088958646398558913743017960548452408368575283702373010935945187546256291937138765021947276988513852985829482654506657583431591636949720263772156675009166181210883944262895316787193064974991757488457127505721915900630349105472702608183728715458758015726724650131105366695318707032961113524281504757938050357584796605177994821619046312501909711593246124209090738195559160861343244321737269571822759345112855421510184015156325480066478834260449388730530112436997891207151438134714065158895071148108568945961701999367360725646359188365810866538787251988440223551656936743608265938358889994518427639067290328497829241490747595825296995211593882129105553564012301096196429221894680200574465218036865220789391397350135962843393241810486456867204706740002768197431840701262183898929790956600429590706821571436575864606741009597750247197753283229335932418519249561862097936190624188089608303605891000986014922203659150395210603281553587052105453391499533181384284221749796024553705160229929170979711189740691422398696239816481112501788396656684842798236924036831658836707476883734815369672327791074083314637084000721799793820004621208923967954002307605037121635107791006845607112345223687563997198479900818008554984879830091098585849877165558243058651814263504152951643755232742594844523685245780451568016361198043555210223703186279483494237492495750418537915930306499746072952616537881950461173403257003253265278952261633639479960043056977301772383816290633280121867926042788119040435071410519866739563066718630959251761853845438238416490325010519012376457473210502101717285349134325225506768685913773873515268873361971682541582504762742369212292811313637816755096494016005210461010097121456550611124661241352681790880074068509260471642324394676542375296907246021114461681999857542578052320726147091085276324456277096145060076013598078967983580886108542940382953843859103647541277109614580023263745568940691735745208405336754683529127915304029809687858365884858049073031152855805357857400505159074481449943419076716454470927538524848439880205425470358165146913003889970052194408613281368994119363987437102709125420514474464516066155195969295728405263402857911553151416112991671437512186173342018318951822809355503179389461017255040042341823927596398098214874540862493343440481921131422162334815856821687262950660364499502995015632571592276633628551091466306632939287705941645776039736583093132070949011084408364110795625073031048987000759680080437470811473293708650692065119549001375233052128617821745186259174630324866125530220992296077343239852088091486284111654407961370904546748990631178585222507661048)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [162183666145628870042725544627421124610,3773421386808621138514250176516,459410260377588336681719813,307094017812561588903417938,921958352702414641652853530386900663988779416866199637,36750166096499361028182,276877220524476501689407575,308307963849053923833485400,308310325320560923475384409,3169263123504034425896656476251,165508683404831952562592046547405051996,170826001046115568353288879956286969949,152878501950715421515905871441483733087,165503652782926831632066635954174761056,10385802025136883935279261779662945,10142413177599551355144972179085410,10385851615280202633383372511418467,2227012525008566701502723564333338594580581,1208809258729971744430760542055930711971942,10304702158946406058651975116920935,1355827191975905247057176412669874427074664,10385851542738455350496850518906985,10385851542738455350496855082735722,1355841817297328231272485987768518452123755,10142165521884764038231549381875820,10385831759877228674463770556143725,84416120086063570990229074940846413934,83086648671663730686843616574586755183,83086648671663730686843616574586230896,1125538956567629840862081729957992614000231797861062769,526613087407054526657411134312294024053780306184667304367953451122,153551436710386915750320277,2525696318617334709435624003736,2466261898843615305824466573466,1257898212762012445133373872284,1257893374253964196285978581150,991017906993312095607241395370878752692384,153831165480974957618437477632139277561242736335010,10304702135969731828150133280643248,302264220266747311642548414,308307963849053923833583807,20203577850363389209749064449300705,2416720116099134412842527725845,422945295567222025671281398040982303940083142649982838054459447576,297428516934256595875502361,90989360999756700192360800262876576186700610083098,85080734004689179900673186410368112925,3464767863697089900687622626064670174579999464039494093828287909239139,10884026937243897532069148304969246812118620518,83315585052697741264693661280884341652025735289194,2268149173217337386396398950763,11463966107086838174090522031710536336195492210,297428074212398826846361972,28383405305945088587083985111295490808960251307342937576494934584923691466,3464771155511046711166102505833320654444011052594771443831737582262748,3853654161132981387053457026919184903013354607204704615685864670404070319720547912148226787481619635312796058531732036095]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 2254542181165910812392849399381353261479491912660801401897046283314698389005114562900712092592279170230208470494079473969815361501007538430693719329330091606877535651397870273393184157068323740563775720643245779003615529864197735096081002584888458411481985341509267079960035176310616702988184499946266945045580822902208101660464304403189899772052714410803027939548300240898183754605218352923818877388003283390984002736693461205931963234235424720519889301580693989730392884103586738777506836053070040734986055619510167167697916353029553640651527705974958209126575579597162039709201416559208514687512903545415683251342146435198503656098366739450226550924339187871446346646977546570784903565832053409833051798013790755319302797198608128595211635049398258366887932974612223348436990663282380817704448961879434777961819994566532379532511005058294399626544071722238062518871192356148557168858397408161393301649022626655922809872845971966695726842721491469802181437666591720830701735328737974312845915854424646117435093393034000799483617751399285647101529235403513616135990949060196173931655058929976435501379456518305351640416956763346136994631417548909941321890256607652459147638193946069676387410289886804273958003003101785617097834326399745468362769993691360508614075625645273636672757322470950079232562313957914532323945618701467926384117449514576882411618140402003217957483648390627184636253743870499448742541928332528265339683797303350396535954516926287069566401594576393406025722314202506629145853321062599258844551733261064194885013366632623860299769099962260805446503306423552781228976007019261248221895282651669275578711449234105487990036320299216500846836359396239297558693166599503254423372515656073479614186248011499521285863469986501707824889617935153718936040196976025510056420269544374365345392160448695499496069170226390228310433324026302949082787887276744021988000129401009590270746127302148510406236795956576082637456416533697306476113050926760551132621195294213582772165550682190939992260999285255919770668691016786962074941468002018178347376386942517436819683032570072006822781175181754127560840771101952635534595259142814901447237342587386567226459672419386989228060778364053918925887808742398534475395941596962530293950609139890770883917813754569672053940953217993943485054932226262978802544852190704519396615413676815572767373579825381107840138728780799041220908623632412910031139986155980383811942959259175624561537983586269484566113405750358966259778450105475770943224035512824994930001333595271635565502456835292651746173642760561338005617131672884945881315677448312560189650551438618931825331176660975165806701968787910626404423565380534215732266395636706521431792880020918150839510817619381880459624816903030213711457190866253820467440236642778628170790785784388946939356491639437570403712567165058350888504040315183289334603184679751361284811024171896312221833026708781781605421717112692980606413095981610051428165008774872267993510462857415206630799157321557541418253872278615527761909544788752991376180721806227408286)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [664559417718400116904120838641510020247820094964177429,11463971551604627779462686693076286362866391636,2436538038388404773580211788416,28383418785920030277503494600894070757155159483408330787099110153104562840,1267801731894731082500184087211,20122368935419789124583008286710553,286548627387671304760990490,10170359503503142244224089604973641574497819423,155536227834967902260285081408400726817,6302376009349751958505809300265593555576100541151981771554,3109852884902137712962876283683,36749859820935689575206,763338295549547301031048395233779688645479736729606954,168830454725803101340374023214653414188,3723878398533872721526152502062,14766604454508719723234773482740528,308310325320560923475483447,169495149952426002884459025143873313601,3109856504005696956998245325681,90989450186435845987719400252851952122480102677374,1399362066644776029873116540301456363396018,422945295591741954325135543549469308477585574468434194337757043637,168831428380554890646234972795497257914,2367221859996695764190116355004,166173459780896683451999504693614681021,81853548197512646098876070337838983211500058876868,90622558021478124944584250929964546587494340762570,6179767406347280362331983491746718714275111403454825536465,2139420334092844190245998304210,2297893584083135722607916260308,1208826541371472343602591231437376753703893,167502768866715606147261295601824963542,33797804220431612353495,162184396292547005003092458127895501784,10214906550055105641757138561948351749762522074,6302376030178737443713528358466879996934620833390404508640,422945295886136763443848643683869918672826948645977720826057399269,1047161832409672213115438704771010782911081335332314422410596775015274179092107440015729925119]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 919256871614068522318553248182224277107084633980178999904824687614184824450628665319440324395224054057122516542592170329718615577002053865311964526410033860764387191830201502226965133871914476912074354158280202813257517547876807995862507066461053338679228110321149960239984818247267534729220198141085229766213929296895379699909212970614268123206228066406574958708463840604878646069497484025298858845220735881682408368194535520830681016446392496987223540838243706862979805798472083821972155173701742301487727337564760121425272704309172662106108051212628963323130084165405699611499473551827367799711192242435478192245366649709040643245048802979864105015007615158880550293465389160548439656675507887967764874265640011878249402964293056511349288004349438538485890415539064890742798509226891988606248040574569753910395856119503100128272752378426403211385906834713575533073328081164707462936179205184611000447893605459922248160940647058318588265717573551941182801823763883144092269227396356097626742353385509468094296202590134783388854601898808104032236034213850349496059390822712652825736398948876730008690090678585435452334670723615093153549264591718265339239230119681826670761626489843983485928061068168826618929047328791416363412108308789408995267880585641833379132819792562635760118167182449589372338612119680974629774036489805609600845607219648479859140536878983008177410886236515693742344979864750202215939398489220110075711549759818374364252495720739680450688198461700477980650777472094568032737008248672502891152550956190315955061677498568759788976159848300997077778051312816014558935743876982479327417312928483149253154587361083761571604670581362909354314277866372688179446302968953226576301168090961673843608500669376322074948063271559803308174060320196644315689322445721063399737331262686164883374199336395832641837883362188167659609497382794895766020352350644439442713102437930074621642996281731573700519135786526633286635760358137448197540242929468333595883320366087665546996557178975191293360476646105144292843919667694564987881982935492676277426725543016623138333107399943144455791660517028585949160854175733034298354941166265512693570651780362005435002984621718452876630179820506553092253832950290759965415032876855578675092199823417656974525453134620483094988263119574826314037620355083279273886752182409369410419081440594282360638624532951122519937900998065519682156519427983595662445229365147186092241733710422561366196813050289879246031054926933151656118192541908631784079166383491586336774395376229043904982697439280207138111598215269735271909358399193542090582470987413424773922756017178003635829101047653969268092191931744908321934586242039274115302988417996135048785636453922971261650952248525740251715158609166356936276497943283873023194926773975865724398646968930716730842480883394184844805584535215953803764689830632206326158358875622411711887135805085222418663681880730705249303320777975056947595492664247639054762892)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [127827372120321315077568191391960748905256513821247019155853500020042206490739734823738386,15603927260781410531929711465927271049165340844229878413125100471547986059627777137758,28383378342697569777255801244653701213606663691950858747300984966534306911,1383073043468622904102542397448981231377518,252573928226992393530623672071119346803,10036511498106285177665822260178666558620114038,1263270388335728684155163454773026677791863,1263270388335728684155163400729831149345912,69429535438468856905890855545386223384171281849468,90989093341833595570523435993649781287095954513021,90989450219102949561275941329747595485970001763456,11107034379256586053168942863161577467822152846,256317952580916272591182998,90988870247249385750206958314161521713544458607771,165508033872532901596220378094083677387,2466199027173480712359175757009,1355847133884495709248352194262714831019291,3235562235667238046253379394660549515671684866632093586448987112742374,696981373615975810048128034555024592477672,36159672096968040816106,11107099725436683003661732284338326161436909037,11374741344233142927625930397369629288371822063,2525695110135119783458046680560,93912587309132961017588138003858495418781746798066,85080896363065285325252525538802048499,27452034198080778837493,6302376009349751958496504460004956298195906371282040430070,745385576194891362805972570800458964591345206570982905,1306838495002627783661404677102453683691004,1328614575402279012297779834240805805694461,93912720999234713498951415532396478622649649995262,4169504162676387921665667276287]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 35894828738783298633192953455123706215620962542034917566689009816488816826286959469896939755615046879339040769211284440182240154734126667477445440680407848950738937887504019433131758770138541505403206994754898451113879805701778991331703615884991376333875337433014643114281373669920355285646374724043975798572653351853800632633500368613210286274320129546968704797510874293015117226292290020147606187917598749418209487357103253954387446566979228615628968121632407302193557215271593929546010593841031561447075823797166260519972676928675049443980378713498314105567150481139392032634987793074092234213332249581479367674169900163443331281430627006369364793646022050875856152560861787076309494228920125590039120544220808608349874572325767694585065121003559799697698300788608096237752086094230483398534711525044791124178738265391779897401112907824447682663675109029070404609449786572605361658002029384047704676849470787373344156706897764494266823181305521739373803500798508361121954460249371061421803909554827934050559760489370385040302452566583176251884414137564392078798352339916087307285417792536056712331161698456977194248101458675266590731523088086180449308431021378251222495572128779879919347076166680998931507496675183248418793504694961501662224583528526542296698749302271664812686772249378374338800691971444825526816056882895862707671834279505215708173239511770225535843896216365351630457654631705987723940776963538384810297567578346676185669888563891534227218710380665418760395354606730736364595854478121631935235360762272228870770536848742089037903884008387604660353444139946565210135315031322858008325128586050552834844946709870141557361206386933360790962572428414162729373337121185200460324430852410323157317335839996198842248978706804263320036728416452898240658784769652942475707721020123409739091597204768589718510343381532305440919353804820904336909534212656948950112326923573653991412908472898133099211990372712017335429540225144760705764098640213040010376706931992182606750843213750095898696606087664889703361816745007552019774900476284025946895128338585627989454015251372992000769995898910607910009986563445854062565616810350600594805226425696541006575942681790324797248746178234024929806386480686340422250545970938144314124248544462167773359452868656346879452974738861133101499200920409754473828178659941629866737401296884802148259058692693252109390968759421594947244096949469624308766454642236896049053244665658140001654730571154516154313740843719545249930204812034533431328493843245688057880490678183834960724562953570054728601882156229540032062137809480156898411424200628379419738553137687941795917839691264980430175093947034121995826225251608441256121595294548927167827180606864328474990865327950713078377550203691288912378971320178346185932065167762355291781171968818122871776011766658991093761528457862077132735279096474193090229095241083795867723283800747887133261416635480601918118777424313948430186433092525428470581214518807721905846812536722711634068547041740727282824)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1047161831863207647094492667354592042137012350110830187776507744821018750520335915933089308165,11240795292971032081820314341536820741876391431,127827372053614214733214436932933598893678265394388426729802398338848178758248786060811784,28383418785908579617857905329486270108167375157632964289426866348646899264,232516635248631418844562824771708685265109829286051988866898265074477225123399,414717170448712303257365547781297502981065696818519720487879908943,28383405305942477312762064251473270678250876931030043025755839662734089939,232516856266280774146146830348069033396247137475673941549969739655362003246807,2139382854588531024339027533528,1241493646080764595533048503130544547864282,15603927252638453946925590445914745958700960131111053751758682714161146258195125018381,3464767852448278385594167806556095187448375297099202630612410558226190,1904776276950855703775344170103617793467795761483413846110085769662422137474817886,1399406600569382589092942210967993635774306,748378731548112407474945139406019847091469864691965797,15603927260781852284135826665288347315024545868685483400861662310149518913197916987386,3437802980115807996122094593780171198252178030755893606854096567607295]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 678545243640015253088274346453909745370285966261761721612256659801486234741519095267336424420556780471377965106894953510095364754774780816838908890186255310400579930740244408447703016181187316157593498617394351281806629329524299615080161883289857769389952319240987298176589952334580807458572264099386929820802180237539163942973189780437750489806486086195320757285088437736915063651789766180630169696443834431021366399052285351091092109143480465276046444796243199905037683772263768517773909225082748071532734132268749303797608144330920807262968726165867911076402029599965347285235718934475085312413750700304722606515443534762522120780948001687230524625129645854314013152445131261376235704031740217473448097956417015166292502362931280653666192051598587465000493440069151430261081449943136149854256964226712773696325735862594076909794225978677169315556056649779360513533917369684944933046856569115922319269158432126745032740167095145672733812903885937810722588234257239534177147040045238657194769132119078021482469234020031446662142691649174758171704197189419251741346073489592277426566076900647836897374352376572110635907156271466512146089432949048413863821030504069742120585837777575842368764355626122462814315140423340170717630346445033957449897991702951374596004249638856861986270673921032835698838062478320101642686179741158118705376054690999555324917305656723933143103311978763871368153076211498565619535459145381362016313664582170201579518675534734887118446903321277884236191793038681178556316078179747545746729837527849176181486327033037762507685157673352609986594964813216886028820486883127298182447687484547556204293687594243779748705745115505191548218349695798714313710278079116589392017221915870531483733407219719959561240669817452188685156758460454675385780552536717725665410353364938705413642327653298003832004406271080918589533180784212620104368502685701709831138599012191395641305543906008078387245999875662724787096119637971925917356469323609614871681015771903195329846550844843236858627406088027911273770151597938451993197951520654844131691343287112333722996137741933853160767249126091650218376193228179301685714488835229055522484947401194233964509397513647428053807517634419011276606874915175397627378646647021189809041758816481286436846786082800409141536311006574227943990831589503422056869932246247181947236801656884525390419593058127150489358588993500684854413027434205267339373536635110749304778955777672895198386548094463874865662691675144736046191264215231828659198863768826264465936908379972537038191230074819494821615326267971051582558134036926654852036510539438205079296561073103649658550754289778716190313850029117001967255531930587156308214774485507862177840297495869300983474381010764238601442928943794165696607050381493857301720778402272134406657673480581287461157180953678402313320553874933607040532817956043385274905612903908765)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [28383378341061706897225039943852620310224298872904538568308896985517039958,664559417718400116904688765918662706903161573287338357,2357641081772575587608109084466425569386871,308310177638429583765119364,112912063960235984462128084857270606257338017292718,93181970294936043341008060450935683013611611103664,252572792114948979608588557295507906993,127827554267762041821093591869595039719080130991345710274474068173657745728345424958235104,316485695103992762289238460256160907022081641783077282472461392306130265672201517120187819341794289510641235856892415]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 999219695769911298984475930771823237568179395301659160767251571570339370873540551136585976469306291399407516112856356345487083821317635132729377883106386705505036993269629408190457213363285783441602228179956606691988733731330782161893081866761051890451476049634283942270534173717788667326677066997806725883889017460909027537409183908031673674440749678206693178164013499365813338537548087532031989763057950013331392662852899510514121364119133069118464010237214957909323350311838517711948903894709913974934418461818188165722020643399240981242659986297800674951751965560765899994242985484836577038639130045090825584925799720798180650050001375076082130607711039046493189449972610372465368171938670280716447724305322935384657076386770847802429162023342669125397539007766669929922349361297904322398628303021359840195168906801539483470915112724741317834795407145323409056019699423988120821513528799318803333790708502931870497531702847674190621545165529295853186946084643564212872350588801272568544759712795386826886539329400640999014156653815582604283919861189547823628012957113217156960309991409281730682817470773234000180075982526613917392060384538807829312145858161360693172784676184295574392493025026667450096029984539245973495408876578336531324114812223918441826094295885850051529640956095390268544781166559696711736680456030877991612977584693572469064251299196219046086579290745734574094135997870337521259812605502384196703713156214618142369926324208306991113640888070741689758915405155709796702098500035172858394200467182636528731022158412248218160253421723144266736011624186388240762987316329527265916513127940542081970849268277780282524474853384233886120395590784763822895231562149962708026990533827386296068159440380526368248545355084701531469435348710670654094750073558190138585831314714990809329268621456636698127872427513803551937709782885210941155200506481098090300770413611982040151586998615034438457959475091547694790594495480735427603461444778392748871091471425094905615560774997386504032803878572539060709435509338518684142143800777487949487229234431585878936072044235741751070988681434038912756997423267309993861968211022163540019000985069742540772724886288564223244483801458361612356578503947924544459658002698942050948036716651395507412987182283631066169606808343594285133604493338259066245213352211337771014281951613821774333575619231481613021352660886142324414834570278874903949772565108381456374630120502657135632313547275472060185875782815506526585023562751801706848971422488101379015409679077048517391861003713481799796768342586707301258438644956812400055061355365783046089899214241429420908477119297341586034075713524826219838320663298596683790542463385597743964960781144098414810441798441365732121620608728707370902444899980434190265332417353441864251036508182310041477105245734128113328838374900531847312040088755492505642201661746830918002597198835223365254402105)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [10304662521888474695974738365686722,422945294488315232616921593579877776282908339170907291418404758467,51629064268593168044003364543500069598845990320265359170380740,379619974628471217819820997,7871441898934947078282849026930468157096268791046247490507,66504034169943485625515304034053995122389917311961,46408252830416905764208795625849718115499338048491,4463010185294937658148403963364118148547358848089833284604,25962752096817538851017276697519101,1248212286340958345366981909528585135339875775033844734,33751197348352005741411744967599103]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 4084680358501704249741510260847780174657496099212965996984335672032294747436719928960881702798052065949590043538728512252365483478522475945661852918031750945522115503161613531963453022374291125756088052115533435107142432391932855536186691796134342386344452287640262420196230906737267862839035021785352579368158431441161771128423717741682374645619920440653172783208832406792131537257481469274855018932048503656853419284404881896938269173076086874923612327755525041284626276974090354911461259624707587394746334656994540426664895936787212659395470067815155309636778450509666875271436214307068243656967240835301089895092814239445770529559039608976235996568329807403820693238575619619156948332189734015723493299726864801204127304905522926305838618234940181135722225987528525974169425427515394125634938511175274586836827515055514136798476066347246898756857529674032825875097891912594900827476466758294998261985716873303445135157005296859535779604042561657903917883177905231207382124319051903995127947849185358490973163057077282851003643101037306008943151019075898618356831385298555704150069394683298637748204621205303163797430168986719385623508551431018201206188971360983749075979369184754896041921971922507604267337984172877505711328578283842096067446148137962761712783620028581579180664668230353873700116678568917479812209868637108251520188229575131433287919756128458683202291804038796154111201664510005669977255163803388519227730461214113290395095386661411057330374456531789664615531456642537112940256311259773302831387683956009729448628092359715618677984287862784858281121894743540322047839875780346637999637023369618547072405014667784444885947021286488185176820494688035447316685219964691123377322765492086992082075101282390436390938314174269540232143261408739606695952531485940426079036595829903552709473753934641500296034962525852034878416584561129556031297955703612336976744524194331787321249903918212171281326923629571824930690318947538375028063647567042376901996692286049635808136626309680626009861806715819562672904893357927236255032403107643745648641031256700202114512385189407619937833001071397873609097923335157169203880208111426120745727101831433232238191881059016019967311366549889235866047629830872961296348060304197651743161687742393328635077913338079721154888266534045506333085573609077284329705253072170676067694640664926318057129697415003066948369555405979160706981651268887568067694334748539705840794578716314337822986231011104771899643943906680973465692406312568746230243712169475773272262159643488762551036742613401604918076059652229633568742912921021311866425933678677169895657773776574991137561216363656075157062266383131731523713345874550207842789471748921317342149561422648915752801227737372942918481437774539254316055019994880005325442026839613634028915661867426371938245426019082484110639619763493477679748652396820072825901822762347529160976771005390585007939861971222373850851331788)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [51629064268593168044057811716293673862659709371448642629444624,6302376009349751958496504460004956297753166479323292410898,10385831774383895787981550281204756,276870874195917603551454232,20203548091438476483287087406523418,475134706540772877901374495,494477519654606944696673313,120968835175922738574861149528799847474,473925781585963740888245301,16771837421769348395795847921613321658751034436,117293624564035938356561177470644715352647137371212,18599812482907747408255662489837161895642833998,120968023790391191577770456614251013199,120968835215541655535343843232401728597,3050356800613450082207563687001,14318069404789543365324659080500817084430459994,270826244899466171747705960,2971207224918288568648252925039,20203617472902108736101687099794547,270826244305052593585824890,304676167326363787934246048,3050424504739119251528302044333,37635519740046482908334,51629064439206677022874290529629324805471426677526036678091974,84416120086082913803378940003683935450,3763492480381408793662777599196,165503652743293401805607722980340016351,310731571484855546544858336,10214977356039682403246785124822531138198906096,169496773020628554313655376248609383667,37192905966452840244468,310730685608794444258813174,170826000540958650740348014872212743415,66504034169956113291504976131787874840337967785209,6302385010738782305334541168678587005911822331798197544215,6302376009349751958494507129436831932297664105460450370853,25962752021863400093072133259568422,3723878399419406489255348446503,544801047920280480084008764471606270692048633898771752,2270484921986283377456833683484188441617705,6302376029811220906936108563062067021989921968973318890881,208698693768209177803554075316784113044,6302385010741280043243286237538784783111515555999169553818,51629064436213521669620601350876082919750427857322518489507230,51629064436213521669620601350876439453736034852324403563111902,22888972662805026297947206706868687903723341988843088231384045849492535746817829021166,20099611007445009568476112327095121153073369519402757175497384865379100148,2705019010698977415411027989495430272361566744261378587450042258731941093004256767]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 35381313507032592323623166091798167475318610295385728651549017420190449713809837121840786935276810609587532905159230465931223117874136957263370094223949481020397173638316471852666713826851892714026081911743904751203467089582582304854688707737442749124069162952790621613438282636438926859589643556635250469147735388261917157446514748521869876053891598307138081647395824534790133185221145233630136100144392013068601031734307941646839066432865149245890205619342775047032209932380048203783141268997779988174827748860503212723895286524568341548301709765636797276737718951028907703642812337834259887898237678494988359827060117417803014829238633919219195633601776252928305591571083706557194443908985158487404643151473994673974545535480724559406282948680232188055665664227154451617844578702237135809689953872990454754873179778880718336613577055889147727506353529624699575782231889984805920585100918877397729776112799094539838172685819653092483758892132179055353217852140428007318123598488769086471382022135315675942912993730512108492005570966508276923444234450732742785853322163604098106876095185572006962844402305331220484039496801062429641285660210693904584468847650110356399378602084063729438687013542429749313767065932528532735640987569809804210285884733861609428512352926399640403091500911999408637611706211496265316400562018826137413973882776443139046944686577583368743287003877972292946548981951011709570804885594406343475668299259616965731007660603261844844701126045370822433564347551302794352107750016349574289611793292024436737293693386175054742605475286035044495344460972620691679165862361764112534095003016474325192341611485423095665692664573327557321651090063040388624131241473623037576299283823499335263053383038896460737346337073983091152736255120631449888835416775730589764196914310276621297246595725100194419776927350560722672364644119343813291670948813341020418389707617760016972167330089896515424417679936807082830479489101661725604112804305527491654281440847449089244824786373433036641637027650304269189356050877008732541600637466902516885059675652928794359468412072067829646587913544894457903107364928536376774547295764008902585985008560818582956968706500822679834494436595671521031495924572337246309534369634855926808909706920474085943403452821257987574261678331563893376348995028046568099599003396553233540349440533162487913733226608677883577971637080556303799804541859620100721093152414055249067436166430929309268569190875117045159149321219023147672302742882022124515434490650142453211728749122554006997749750335120476110997015931040932611401593707041355284893311890562391558111693759419165822419342438267627861260933000349049189082550377061324700397868291057832453253132808502067678467146369258151437467196609570557294284569689518103621283703303855913337245884432070671027667127239421636373370866875601600425087282310028512934334521633424045561950173250468969055328549641768175335258772370694082858342876795079815913702369459250731161026467059133682147917014760219735519149675354722041989021140525845287410916036350149444819921680445485087524583689268886699759771331693590994457325314830539209493587011088908716768994619945000020425473926727606030843473918517665876442656892180540719857104838444164866433592663233671430195214490719963045579598)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [93912720819558977462269413995068610132830917142446]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 431 s11 9728 (Replay.Compact.unpack 431 9728 420590160473879456621915866455032110693441634405667909360884643280772065446439461285289070006567551651624576773305041045837951005130903203550942505657349304924544090473845348849977584046064965504609233635910155899014173386647615491204473113897379362189795721016885698497467804841553085525126849983475373436533742464103349903020499358286258302176230146336598827693614887598135214269744119051374790874952967187375161738851720992689652098495017175768818466820031978855949141405763620942551710029743906102633852345298634474519074328318768527147561821418082028274780874513318212164575182404756078841751204286496195504446300000856818492963700402055410396737297174127325653686554526267721061513770836158993816188508379647012788713817135319562072188514507159495487871903053174149907401625886812095737793986532483488539485913898296518722909597370631132260513969357101645878372715013102194120590043656644808244632025893747646957234154155132202764697948438480302177313328654753843301627726333860511732821585781838316886996150211914715947327046183040443200031454529156807921220089165532525657613041431509476351445389169464424748939113146838718059065459737953674967832307952794007376527566624453207601074363620972944388026411157991189076755584727941364730405704820184778380359076273672779999633159579574231545414851827187043660075449049274843712760558468520852269488129155276928127884750124896976375671365386510194004616662932439628741261326130120113383504248594724412052747584351523626478594481847190731164115054280164301649068971434484208942954614413757964182280507639427221769936546945229615039731669490788088992069944478309513090115962162788226213792911154085526448755229017620631626471499062231617281250537586285332063286918282077529796776623044937558445569470633547015168536520499323143978285008159469454945271539892190180073554541106693593275902789493461162535900384562515357755799379695411053412289267920780179282017436356685181145176510072617830682073801501444961044640503678630280922505713653244159933673397956170216000203005222264466929724351564261104448468491485537434533088298136403716191351840718615759685252206944597598359314538312564977335859716118898175764075172951827507398091039659895632904407955200957185221647767365842982121207430758253250372298872476375580715420971986656138648709690614631403795431700349049195141810417602266723631118730787140800004)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 238821184051964653067399920793601164007830105963614811595483980816721813438464 := by
  have h := step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))) 10158
  rw [show get s12 10158 = 238821184051964653067399920793601164007830105963614811595483980816721813438464 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have bit5 : assign z 20 = false := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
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
  have bit8 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 29 = true := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 27 = false := by
    have eq : assign z 27 = true ↔ Seen z 26 0 := cell (x:=26) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 126 = false := by
    have eq : assign z 126 = true ↔ Seen z 61 1 := cell (x:=61) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (238821184051964653067399920793601164007830105963614811595483980816721813438464 : Nat).testBit i → i=29 ∨ i=40 ∨ i=53 ∨ i=54 ∨ i=59 ∨ i=65 ∨ i=156 ∨ i=180 ∨ i=182 ∨ i=192 ∨ i=252 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (238821184051964653067399920793601164007830105963614811595483980816721813438464 : Nat) < 2^k := lt_of_lt_of_le (show (238821184051964653067399920793601164007830105963614811595483980816721813438464 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (238821184051964653067399920793601164007830105963614811595483980816721813438464 : Nat).testBit i.val → i.val=29 ∨ i.val=40 ∨ i.val=53 ∨ i.val=54 ∨ i.val=59 ∨ i.val=65 ∨ i.val=156 ∨ i.val=180 ∨ i.val=182 ∨ i.val=192 ∨ i.val=252 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
