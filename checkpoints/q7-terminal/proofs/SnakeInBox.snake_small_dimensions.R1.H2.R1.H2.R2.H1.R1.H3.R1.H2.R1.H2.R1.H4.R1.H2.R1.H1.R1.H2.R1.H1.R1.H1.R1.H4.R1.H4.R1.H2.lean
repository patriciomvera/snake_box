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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 10939949187))))) (.fork (.fork (.fork (leaf 58638879653990817760051331) (.fork (leaf 1089541) (leaf 37934023614467))) (.fork (leaf 20342374440963) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (.fork (leaf 39033266823171) (leaf 39033669476355)) (.fork (leaf 39034206347267) (leaf 39035280089091))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 109411541508227))) (.fork (leaf 109412615250051) (.fork (leaf 1122313) (leaf 79791760605869319544422404)))) (.fork (.fork (leaf 84122371432581) (.fork (leaf 92919001325701) (leaf 92919001391241))) (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (leaf 41232692764675))))) (.fork (.fork (.fork (leaf 41234571812867) (.fork (leaf 111609893707907) (leaf 111610027925635))) (.fork (leaf 111610833232003) (.fork (leaf 111611906973827) (leaf 1155085)))) (.fork (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 42334217707533))) (.fork (.fork (leaf 42334217805837) (leaf 95117487743109)) (.fork (leaf 112711552868493) (leaf 7526974222789667537028))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7527046286980775231620) (.fork (leaf 1171471) (leaf 81605370651179753903570950))) (.fork (leaf 81605370723237347941498886) (.fork (leaf 81605370723245044522893318) (leaf 96217938927759)))) (.fork (.fork (leaf 7600770206283894702214) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582))) (.fork (.fork (leaf 1187857) (leaf 82208726765350394861289480)) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849055752))))) (.fork (.fork (.fork (leaf 6493974569610265067656) (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316))) (.fork (leaf 7674638256168252850312) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 45631544647683) (.fork (leaf 83023128322179) (leaf 85222151577731))) (.fork (.fork (leaf 98416291111043) (leaf 85222285795459)) (.fork (leaf 98416693764227) (leaf 7748434236364146507923))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1220629) (.fork (leaf 29138736029715) (leaf 29139004465171))) (.fork (leaf 46732801122323) (.fork (leaf 29139004497941) (leaf 29138736029701)))) (.fork (.fork (leaf 46732801155093) (.fork (leaf 29139004465157) (leaf 46732801187861))) (.fork (.fork (leaf 46732801122309) (leaf 117108257235091)) (.fork (leaf 117108257235077) (leaf 6641530511650192507012))))) (.fork (.fork (.fork (leaf 87421443301523) (.fork (leaf 118207768879251) (leaf 118208171548823))) (.fork (leaf 7896026205551422750854) (.fork (leaf 1253401) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054252200188107194376) (.fork (leaf 88520954929289) (leaf 119307817394327))) (.fork (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596)) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7969822190145161560200) (.fork (leaf 1269787) (leaf 32437673631771))) (.fork (leaf 50029859676187) (.fork (leaf 32437539397651) (leaf 50031738724379)))) (.fork (.fork (leaf 102815008776339) (.fork (leaf 120407194820755) (leaf 120409073901723))) (.fork (.fork (leaf 6862900449933387776138) (leaf 8043492070650799079562)) (.fork (leaf 8043618171440365453450) (leaf 18143888236565))))) (.fork (.fork (.fork (leaf 51129237069845) (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084))) (.fork (leaf 85837127663781805736280076) (.fork (leaf 85837127663781805736230924) (leaf 1302559)))) (.fork (.fork (leaf 52229017165851) (.fork (leaf 86441664369572614550798350) (leaf 7010483411371519295630))) (.fork (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8191210140077751713934) (.fork (leaf 1318945) (leaf 18144022470681))) (.fork (leaf 35736342749213) (.fork (leaf 35736342749209) (leaf 53330676293663)))) (.fork (.fork (leaf 35736342732825) (.fork (leaf 53328528777241) (leaf 35736342732817))) (.fork (.fork (leaf 53328528777233) (leaf 53330676293661)) (.fork (leaf 53330676293657) (leaf 53330676293649))))) (.fork (.fork (.fork (leaf 88521357598865) (.fork (leaf 123705863954585) (leaf 123705863954577))) (.fork (leaf 123705863905425) (.fork (leaf 8265006124671624773776) (leaf 1335331)))) (.fork (.fork (leaf 23641983311875) (.fork (leaf 94019318472835) (leaf 98417499201667))) (.fork (.fork (leaf 98417767637123) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (leaf 29140078338083))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 55528894275619) (.fork (leaf 29140078338053) (leaf 55528894341157))) (.fork (leaf 55528894275589) (.fork (leaf 88255274378863047984037892) (leaf 95119098552483)))) (.fork (.fork (leaf 125905424130211) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (.fork (leaf 125905424130181) (leaf 6641602578041397330052)) (.fork (leaf 8412526040113556504708) (leaf 96218610196643))))) (.fork (.fork (.fork (leaf 127005338443943) (.fork (leaf 8486322024707295297670) (leaf 97318121824421))) (.fork (leaf 128104984289445) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)))) (.fork (.fork (leaf 8560081976655523119240) (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400))) (.fork (.fork (leaf 8560118009301034107016) (leaf 1400875)) (.fork (leaf 32438747504683) (leaf 58827026571307))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 32438613270563) (.fork (leaf 58827831877675) (leaf 32438747488291))) (.fork (leaf 58827831894059) (.fork (leaf 90068884478223274941366282) (leaf 96218878664867)))) (.fork (.fork (leaf 102816082665643) (.fork (leaf 129204361732267) (leaf 102815948431523))) (.fork (.fork (leaf 129205167038635) (leaf 102816082649251)) (.fork (leaf 129205167055019) (leaf 6862972516324592599178))))) (.fork (.fork (.fork (leaf 8633913990596238000266) (.fork (leaf 8633913991695749628042) (leaf 1417261))) (.fork (leaf 26941055131685) (.fork (leaf 24741897609229) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 97318390292645))) (.fork (.fork (leaf 97318390292621) (leaf 95119232770189)) (.fork (leaf 103915460059277) (leaf 130303739125901))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 103915728511141) (.fork (leaf 103915460010125) (leaf 130303739076749))) (.fork (leaf 8707709976289488486564) (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540)))) (.fork (.fork (leaf 8707709974640019669132) (.fork (leaf 8707709976289488437388) (leaf 1433647))) (.fork (.fork (leaf 61026184060971) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (leaf 7010555477762724118670))))) (.fork (.fork (.fork (leaf 8781442908838841073806) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))) (.fork (leaf 1450033) (.fork (leaf 35737416622125) (leaf 62125695688749)))) (.fork (.fork (leaf 35737416622097) (.fork (leaf 62126769446959) (leaf 62125695688721))) (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62125695672337) (leaf 62126769446929))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 97318524526761) (.fork (leaf 97318524526737) (leaf 97318524493969))) (.fork (leaf 132503030849681) (.fork (leaf 97318390276241) (leaf 132503030833321)))) (.fork (.fork (leaf 132503030800529) (.fork (leaf 8855301943827497287824) (leaf 1466419))) (.fork (.fork (leaf 63225878454323) (leaf 63225475784739)) (.fork (leaf 63225475784723) (leaf 133603213598883))))) (.fork (.fork (.fork (leaf 133603213598867) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)))) (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 1515577) (leaf 35737953542169))) (.fork (.fork (leaf 66524816023605) (leaf 66524279119897)) (.fork (leaf 66524816023577) (leaf 136901614182553))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9150449853405433594008) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770))) (.fork (leaf 94905178124558541550665754) (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562)))) (.fork (.fork (leaf 7010609527555859234970) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082))) (.fork (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)) (.fork (leaf 9224227823600260169882) (leaf 1548349))))) (.fork (.fork (.fork (leaf 35738222026805) (.fork (leaf 35738222026797) (leaf 35738222026781))) (.fork (leaf 33539064504365) (.fork (leaf 33539064504349) (leaf 33539064438813)))) (.fork (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 35738221912093))) (.fork (.fork (leaf 33538661785629) (leaf 139100906021037)) (.fork (leaf 7084401006900703232156) (leaf 1564735))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35738356244527) (.fork (leaf 35738356244511) (leaf 69823350956091))) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 69823216705583) (.fork (leaf 69823216705567) (leaf 69823216607263))) (.fork (.fork (leaf 105015911243935) (leaf 140200551768223)) (.fork (leaf 9371810785588751548590) (leaf 9371810785588751548574))))) (.fork (.fork (.fork (leaf 9371810785588483047582) (.fork (leaf 35738356162593) (leaf 96716463925156082222497824))) (.fork (leaf 96718788228421268288241712) (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)))) (.fork (.fork (leaf 96718788228421268019740704) (.fork (leaf 96718788228420168508112928) (leaf 1613893))) (.fork (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380)) (.fork (leaf 125908377215173) (leaf 117111478853765))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 125908377182341))) (.fork (leaf 8412670172896167502018) (.fork (leaf 8412670172895966150788) (leaf 70)))) (.fork (.fork (leaf 198) (.fork (leaf 4899528711) (leaf 6912925767))) (.fork (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)) (.fork (leaf 15503794375) (leaf 13490512007))))) (.fork (.fork (.fork (leaf 15503909063) (.fork (leaf 15503777927) (leaf 69521130762156212991049862))) (.fork (leaf 1646665) (.fork (leaf 48933166964805) (leaf 57729259987013)))) (.fork (.fork (leaf 57730333745223) (.fork (leaf 57729259986953) (leaf 128106595147973))) (.fork (.fork (leaf 128107132035271) (leaf 114912455614601)) (.fork (leaf 128107668906183) (leaf 8560262142083443753096))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 74) (.fork (leaf 202) (leaf 817072465783336024931681452042))) (.fork (leaf 14698520779) (.fork (leaf 15772262603) (leaf 13758980235)))) (.fork (.fork (leaf 15772377291) (.fork (leaf 14698504331) (leaf 15772246155))) (.fork (.fork (leaf 70730204155725631133859978) (leaf 1679437)) (.fork (leaf 42336231399437) (leaf 121510062301387))))) (.fork (.fork (.fork (leaf 130306155323595) (.fork (leaf 114912724082829) (leaf 112713566560397))) (.fork (leaf 121509793849485) (.fork (leaf 44535523139655) (leaf 52232104534087)))) (.fork (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 62128917192781))) (.fork (.fork (leaf 62127843418129) (leaf 62128917192777)) (.fork (leaf 62127843385361) (leaf 62128917192721))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123709085556881) (.fork (leaf 123709085524113) (leaf 132506252353681))) (.fork (leaf 8855446076609906966728) (.fork (leaf 8855378520966094717072) (leaf 8855446076609906966672)))) (.fork (.fork (leaf 102157552558725185994768402) (.fork (leaf 133605092925651) (leaf 133605361361107))) (.fork (.fork (leaf 133604958691475) (leaf 133605361377491)) (.fork (leaf 133605361344659) (leaf 102762974726248130400632852))))) (.fork (.fork (.fork (leaf 102762974726246480931749908) (.fork (leaf 121510330785989) (leaf 121510599237829))) (.fork (leaf 9003002018649834406084) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)))) (.fork (.fork (leaf 9002984002601856041108) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348))) (.fork (.fork (leaf 52232775721031) (leaf 122610110881991)) (.fork (leaf 135804250415303) (leaf 135804653068487))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 122609976533143) (.fork (leaf 9076798002144061571222) (leaf 1777753))) (.fork (leaf 66526426882133) (.fork (leaf 66526963769431) (leaf 66526426882073)))) (.fork (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526426865737))) (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 53332287234073) (leaf 66526963769369))))) (.fork (.fork (.fork (leaf 66526426767385) (.fork (leaf 103971162662587912732344344) (leaf 123709622509781))) (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 123709622509721)))) (.fork (.fork (leaf 136903762043033) (.fork (leaf 123709622493385) (leaf 123709622493337))) (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (leaf 136903761928345))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9150593986187843141784) (.fork (leaf 1794139) (leaf 52232909905995))) (.fork (leaf 52232909840411) (.fork (leaf 104576584825608357357961242) (leaf 122610379350219)))) (.fork (.fork (leaf 121510733439179) (.fork (leaf 121510733373595) (leaf 122610245001371))) (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 53332555816989) (leaf 53332555767837))))) (.fork (.fork (.fork (leaf 53332555702301) (.fork (leaf 139103322218715) (leaf 139103053766869))) (.fork (leaf 139103322218709) (.fork (leaf 139103322218701) (leaf 139103053717709)))) (.fork (.fork (leaf 8265136760400524181660) (.fork (leaf 1826911) (leaf 69825498701915))) (.fork (.fork (leaf 69825498701911) (leaf 69825498701855)) (.fork (leaf 105784551419033653416149022) (leaf 105785658223678075989245982))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123710025195679) (.fork (leaf 123710025162911) (leaf 140202699612375))) (.fork (leaf 122610245099679) (.fork (leaf 140202699612319) (leaf 140202699579551)))) (.fork (.fork (leaf 9371954918371161194702) (.fork (leaf 9371954918370892693662) (leaf 1843297))) (.fork (.fork (leaf 53332690051153) (leaf 53332690018385)) (.fork (leaf 53332690018337) (leaf 53332689952801))))) (.fork (.fork (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))) (.fork (leaf 106390194929469984315408416) (.fork (leaf 123710025212113) (leaf 141302345490649)))) (.fork (.fork (leaf 141302345490641) (.fork (leaf 123709890961617) (leaf 141302345441489))) (.fork (.fork (leaf 1859683) (leaf 63229100073059)) (.fork (leaf 133606166798563) (leaf 133606435234019))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133606032564387) (.fork (leaf 1876069) (leaf 59930430971941))) (.fork (leaf 107598678076773038304280644) (.fork (leaf 107598678076773038304280612) (leaf 107598678076771388835266596)))) (.fork (.fork (leaf 128108474425541) (.fork (leaf 130307497681093) (leaf 130307497681061))) (.fork (.fork (leaf 125909316706469) (leaf 130307766132933)) (.fork (leaf 128108474179749) (leaf 130307497435301))))) (.fork (.fork (.fork (leaf 9003074085041039229124) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236))) (.fork (leaf 9003056068993060733092) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)))) (.fork (.fork (leaf 57731273482311) (.fork (leaf 61029942616135) (leaf 131407277777095))) (.fork (.fork (leaf 128108608413863) (leaf 131407143297191)) (.fork (leaf 9076870068535266394278) (leaf 1908841))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62129454243941) (.fork (leaf 66527500755045) (leaf 66528037642343))) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 66527500738633)))) (.fork (.fork (leaf 66528037642313) (.fork (leaf 108807456308923179341512744) (leaf 136904835916005))) (.fork (.fork (leaf 128108608659625) (leaf 136904835915945)) (.fork (leaf 132506789388457) (leaf 136904835899593))))) (.fork (.fork (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185))) (.fork (leaf 9150666052579048063176) (.fork (leaf 9150666052579047833768) (leaf 1925227)))) (.fork (.fork (leaf 59930564976683) (.fork (leaf 61030076604459) (leaf 109412288176133265261609002))) (.fork (.fork (leaf 131407546245323) (leaf 130307900137643)) (.fork (leaf 131407411765419) (leaf 9224444023324234498218))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1941613) (.fork (leaf 62129722712165) (leaf 62129722712109))) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 62129722466349)))) (.fork (.fork (leaf 59930162339885) (.fork (leaf 139104127639781) (leaf 139104127639725))) (.fork (.fork (leaf 139104396091621) (leaf 139104396091565)) (.fork (leaf 139104127590605) (leaf 139104127590573))))) (.fork (.fork (.fork (leaf 139104127393965) (.fork (leaf 8855504637150434525356) (leaf 1957999))) (.fork (leaf 69826572574827) (.fork (leaf 62129856929839) (leaf 69826572574823)))) (.fork (.fork (leaf 62129856897071) (.fork (leaf 69826572574767) (leaf 69826438291503))) (.fork (.fork (leaf 110620845065368920025317422) (leaf 131407411994799)) (.fork (leaf 140203773485231) (leaf 9372026984762366017742))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8855513644349823500462) (.fork (leaf 9372026984762365821102) (leaf 9372026984762097385646))) (.fork (leaf 1974385) (.fork (leaf 62129856913457) (leaf 62129856716849)))) (.fork (.fork (leaf 62129454063665) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))) (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (leaf 141303419314385))))) (.fork (.fork (.fork (leaf 114) (.fork (leaf 242) (leaf 7986913395))) (.fork (leaf 8255348851) (.fork (leaf 7852679219) (leaf 8255365235)))) (.fork (.fork (leaf 7986896995) (.fork (leaf 7986896979) (leaf 7986896947))) (.fork (.fork (leaf 8255332451) (leaf 8255332403)) (.fork (leaf 7718330419) (leaf 7718199347))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 916112505662633731795905560626) (.fork (leaf 16577896691) (leaf 16846332147))) (.fork (leaf 16443662563) (.fork (leaf 16443662547) (leaf 16846348531)))) (.fork (.fork (leaf 16577880291) (.fork (leaf 16577880275) (leaf 16577880243))) (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (leaf 16309313747))))) (.fork (.fork (.fork (leaf 16309313715) (.fork (leaf 75566940623010503428030642) (leaf 2007157))) (.fork (leaf 66528306159717) (.fork (leaf 66528306159701) (leaf 66528306159669)))) (.fork (.fork (leaf 64329148571701) (.fork (leaf 64329148440629) (leaf 139104933028083))) (.fork (.fork (leaf 136905641320677) (leaf 136905641320661)) (.fork (leaf 139104664576229) (leaf 139104664576213))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 134706483732693) (.fork (leaf 2023543) (leaf 69827109511283))) (.fork (leaf 66528440377447) (.fork (leaf 66528440377431) (leaf 69826975260775)))) (.fork (.fork (leaf 69826975260759) (.fork (leaf 136905775538407) (leaf 136905775538391))) (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 2039929) (leaf 113643749955258445950943320))))) (.fork (.fork (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))) (.fork (leaf 113643749955257345633878072) (.fork (leaf 141303956300009) (leaf 141303956299993)))) (.fork (.fork (leaf 141303956185305) (.fork (leaf 9187586568371679461560) (leaf 2056315))) (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 67627683504187) (leaf 67627683373115))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140204713140467) (.fork (leaf 139105067229419) (leaf 139105067229403))) (.fork (leaf 139105067229371) (.fork (leaf 140204578857179) (leaf 138005018665147)))) (.fork (.fork (leaf 141304224719069) (.fork (leaf 141304224653501) (leaf 141304224522429))) (.fork (.fork (leaf 9335178535360133824700) (leaf 2089087)) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894))))) (.fork (.fork (.fork (leaf 115457138711704186097745982) (.fork (leaf 115457138711701987074490430) (leaf 9408965512754617893054))) (.fork (leaf 2105473) (.fork (leaf 70927023808625) (leaf 70927023808609)))) (.fork (.fork (leaf 70927023808577) (.fork (leaf 70927023743073) (leaf 70927023743041))) (.fork (.fork (leaf 70927023611969) (leaf 70926621089889)) (.fork (leaf 70926621089857) (leaf 70926620958785))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70926084087873) (.fork (leaf 141304359002361) (leaf 141304359002353))) (.fork (leaf 141304359002337) (.fork (leaf 141304358904033) (leaf 141304224751857)))) (.fork (.fork (leaf 141304224751841) (.fork (leaf 141304224686305) (leaf 9482770504547611443392))) (.fork (.fork (leaf 3162371) (leaf 3187075)) (.fork (leaf 3195139) (leaf 3219847))))) (.fork (.fork (.fork (leaf 3227907) (.fork (leaf 3252619) (leaf 3260675))) (.fork (leaf 3285391) (.fork (leaf 3326211) (leaf 3350935)))) (.fork (.fork (leaf 3416479) (.fork (leaf 3449251) (leaf 3482023))) (.fork (.fork (leaf 3514795) (leaf 3547567)) (.fork (leaf 3383707) (leaf 3178761))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3211529) (.fork (leaf 3162383) (leaf 3211535))) (.fork (leaf 3326223) (.fork (leaf 3457297) (leaf 3424537)))) (.fork (.fork (leaf 3490073) (.fork (leaf 3391773) (leaf 3490077))) (.fork (.fork (leaf 3490079) (leaf 3178789)) (.fork (leaf 3326245) (leaf 3244331))))) (.fork (.fork (.fork (leaf 3326251) (.fork (leaf 3391789) (leaf 3359023))) (.fork (leaf 3408175) (.fork (leaf 3522863) (leaf 3375413)))) (.fork (.fork (leaf 3391797) (.fork (leaf 3424565) (leaf 3473717))) (.fork (.fork (leaf 3506485) (leaf 3359035)) (.fork (leaf 3391803) (leaf 3440955))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3473723) (.fork (leaf 3506491) (leaf 3350935))) (.fork (leaf 3375425) (.fork (leaf 3408193) (leaf 3440961)))) (.fork (.fork (leaf 3473729) (.fork (leaf 3506497) (leaf 3522881))) (.fork (.fork (leaf 3547567) (leaf 3227973)) (.fork (leaf 3342661) (leaf 3162439))))) (.fork (.fork (.fork (leaf 3211591) (.fork (leaf 3227975) (leaf 3293511))) (.fork (leaf 3342663) (.fork (leaf 3195211) (leaf 3244363)))) (.fork (.fork (leaf 3342667) (.fork (leaf 3277139) (leaf 3342675))) (.fork (.fork (leaf 3391829) (leaf 3490133)) (.fork (leaf 3178841) (leaf 3227993))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3539291) (.fork (leaf 3211615) (leaf 3244383))) (.fork (leaf 3277151) (.fork (leaf 3293535) (leaf 3318163)))) (.fork (.fork (leaf 3342687) (.fork (leaf 3375457) (leaf 3440993))) (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3391845) (leaf 3424613))))) (.fork (.fork (.fork (leaf 3457381) (.fork (leaf 3309929) (leaf 3457387))) (.fork (leaf 3309935) (.fork (leaf 3457393) (leaf 3482023)))) (.fork (.fork (leaf 3359091) (.fork (leaf 3252619) (leaf 3375481))) (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (leaf 3539321))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3187075) (.fork (leaf 3219847) (leaf 3416479))) (.fork (leaf 3359103) (.fork (leaf 3383707) (leaf 3408255)))) (.fork (.fork (leaf 3539327) (.fork (leaf 67) (leaf 195))) (.fork (.fork (leaf 10200743943) (leaf 10603446279)) (.fork (leaf 11677319175) (leaf 12214255623))))) (.fork (.fork (.fork (leaf 12214919222) (.fork (leaf 15033171975) (leaf 15301640199))) (.fork (leaf 16107044871) (.fork (leaf 16107233392) (leaf 10201686040)))) (.fork (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 15033524320))) (.fork (.fork (leaf 15301640203) (leaf 16107266160)) (.fork (leaf 17046790270) (leaf 83572547584016))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 86871082516496) (.fork (leaf 92368640737296) (leaf 95667175669776))) (.fork (leaf 100065222246416) (.fork (leaf 123154966773776) (leaf 131951059927056)))) (.fork (.fork (leaf 139647641436176) (.fork (leaf 95667712540696) (leaf 100065759117336))) (.fork (.fork (leaf 10201194520) (leaf 123155503644696)) (.fork (leaf 131951596797976) (leaf 136349643374616))))) (.fork (.fork (.fork (leaf 139648178307096) (.fork (leaf 92369580261406) (leaf 95668115193886))) (.fork (leaf 100066161770526) (.fork (leaf 10603847710) (leaf 125354929586206)))) (.fork (.fork (leaf 139648580960286) (.fork (leaf 100066832859176) (leaf 131952670539816))) (.fork (.fork (leaf 100067101294636) (leaf 100067235512366)) (.fork (leaf 116559910174766) (leaf 123156980039726))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131953073193006) (.fork (leaf 139649654702126) (leaf 12214460470))) (.fork (leaf 13893025846) (.fork (leaf 116560447045686) (leaf 123157516910646)))) (.fork (.fork (leaf 125356540198966) (.fork (leaf 131953610063926) (leaf 136351656640566))) (.fork (.fork (leaf 139650191573046) (leaf 15033172047)) (.fork (leaf 15301640271) (leaf 16107044943))))) (.fork (.fork (.fork (leaf 17046683727) (.fork (leaf 123159530176596) (leaf 125358553464916))) (.fork (leaf 131955623329876) (.fork (leaf 139652204838996) (leaf 125359358771296)))) (.fork (.fork (leaf 131956428636256) (.fork (leaf 136354475212896) (leaf 139653010145376))) (.fork (.fork (leaf 139653278580836) (leaf 136355548954736)) (.fork (leaf 139654083887216) (leaf 139654620758136))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 16] (by decide)),⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨(m.upC 0 1 [4, 8] (by decide)),⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)),⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),⟨(m.sepC 3 (by decide)),(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)),⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩⟩,⟨⟨(m.upC 5 0 [7, 1, 21] (by decide)),⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [7, 21, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),⟨(m.sepC 6 (by decide)),(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩⟩,⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(m.sepC 7 (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 0 [12, 0, 40] (by decide)),⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 0, 24] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.sepC 9 (by decide)),⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 13, 25] (by decide))⟩⟩,⟨(m.upC 9 0 [8, 25, 41] (by decide)),⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)),⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)),⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩,⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),⟨(m.sepC 11 (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),⟨(m.upC 11 1 [10, 15, 3] (by decide)),(m.upC 11 1 [10, 15, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩⟩,⟨(m.upC 12 0 [13, 14, 44] (by decide)),⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.upC 13 0 [12, 15, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 13 0 [12, 9, 45] (by decide)),⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩,⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩,⟨⟨(m.upC 14 0 [15, 12, 46] (by decide)),⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩⟩,⟨(m.upC 15 0 [14, 13, 31] (by decide)),⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [13, 11, 31] (by decide)),⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 7, 47] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩,⟨(m.upC 15 1 [11, 7, 47] (by decide)),⟨(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩⟩⟩,⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 24, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [20, 24, 0] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 17 0 [16, 25, 49] (by decide)),⟨(m.upC 17 0 [21, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩⟩,⟨(m.upC 17 0 [25, 1, 49] (by decide)),⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 49] (by decide)),⟨(m.upC 17 1 [19, 21, 1] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩,⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [19, 22, 50] (by decide)),⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)),(m.upC 19 1 [18, 17, 23] (by decide))⟩⟩,⟨(m.upC 19 1 [17, 23, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 22, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 20 0 [21, 16, 28] (by decide)),⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩⟩,⟨(m.upC 20 0 [22, 28, 52] (by decide)),⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)),⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩,⟨(m.upC 21 0 [20, 23, 17] (by decide)),⟨(m.upC 21 0 [20, 17, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 23, 17] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 23, 5] (by decide)),(m.upC 21 1 [20, 17, 5] (by decide))⟩,⟨(m.upC 21 1 [20, 29, 5] (by decide)),(m.upC 21 1 [20, 5, 53] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 21 1 [23, 17, 29] (by decide)),⟨(m.upC 21 1 [17, 29, 5] (by decide)),(m.upC 21 1 [17, 5, 53] (by decide))⟩⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩,⟨⟨(m.upC 22 0 [23, 20, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨(m.sepC 23 (by decide)),⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [22, 31, 7] (by decide)),⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 0 [21, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 23 1 [22, 21, 19] (by decide)),⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩,⟨(m.upC 23 1 [22, 7, 55] (by decide)),⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [19, 7, 55] (by decide)),⟨(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩,⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),⟨(m.sepC 27 (by decide)),(m.upC 27 0 [25, 31, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 31, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩,⟨(m.upC 27 0 [31, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.lowC 27 1 [26, 25, 31, 11, 59] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩,⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 31, 25] (by decide)),⟨(m.upC 29 0 [28, 31, 21] (by decide)),(m.upC 29 0 [28, 31, 13] (by decide))⟩⟩,⟨(m.upC 29 0 [28, 25, 21] (by decide)),⟨(m.upC 29 0 [28, 25, 13] (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [31, 25, 21] (by decide)),⟨(m.upC 29 0 [31, 25, 13] (by decide)),(m.upC 29 0 [31, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [25, 21, 13] (by decide)),(m.upC 29 1 [28, 21, 61] (by decide))⟩,⟨(m.lowC 29 1 [28, 31, 25, 21, 13] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 30 0 [31, 28, 22] (by decide)),⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩⟩,⟨(m.upC 30 0 [31, 22, 14] (by decide)),⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [28, 22, 62] (by decide)),⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩,⟨(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide)),(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide)),⟨(m.upC 31 0 [30, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩⟩,⟨⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)),⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩⟩,⟨⟨(m.pinC 34 1 (by decide)),⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [42, 50] (by decide)),⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨(m.sepC 35 (by decide)),⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.pinC 36 0 (by decide)),⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨(m.upC 36 1 [37, 44] (by decide)),⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [44, 52] (by decide)),⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩,⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩,⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)),⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [37, 55, 7] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [35, 55, 7] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 39 1 [37, 47, 7] (by decide)),⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))⟩⟩⟩,⟨⟨(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide)),⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),⟨(m.upC 41 1 [40, 45, 33] (by decide)),(m.upC 41 1 [43, 45, 33] (by decide))⟩⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [46, 34, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩,⟨(m.upC 43 0 [42, 41, 59] (by decide)),⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),⟨(m.sepC 44 (by decide)),(m.upC 44 0 [46, 40, 36] (by decide))⟩⟩,⟨(m.upC 44 0 [46, 36, 12] (by decide)),⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 1 [45, 40, 36] (by decide)),⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩,⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 13] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 37, 13] (by decide)),⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩,⟨(m.upC 45 1 [47, 41, 61] (by decide)),⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)),⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩⟩,⟨(m.upC 46 1 [44, 42, 14] (by decide)),⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),⟨(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩,⟨⟨(m.upC 47 0 [46, 45, 39] (by decide)),(m.upC 47 0 [46, 43, 39] (by decide))⟩,⟨(m.upC 47 0 [46, 43, 15] (by decide)),(m.upC 47 0 [46, 39, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),⟨(m.upC 47 1 [46, 45, 39] (by decide)),(m.upC 47 1 [46, 43, 63] (by decide))⟩⟩⟩,⟨⟨(m.upC 47 1 [46, 39, 63] (by decide)),⟨(m.upC 47 1 [45, 43, 39] (by decide)),(m.upC 47 1 [43, 39, 63] (by decide))⟩⟩,⟨⟨(m.sepC 48 (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),⟨(m.sepC 49 (by decide)),(m.upC 49 0 [51, 53, 17] (by decide))⟩⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 49 1 [48, 51, 33] (by decide)),⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.upC 49 1 [48, 53, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [48, 33, 17] (by decide)),(m.upC 49 1 [51, 53, 33] (by decide))⟩,⟨(m.upC 49 1 [51, 33, 17] (by decide)),(m.upC 49 1 [53, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 0 [51, 48, 34] (by decide)),⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 51 0 [50, 49, 55] (by decide)),⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩⟩,⟨(m.upC 51 0 [49, 55, 59] (by decide)),⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [55, 59, 35] (by decide)),⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 59, 19] (by decide)),⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩,⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩⟩⟩,⟨⟨(m.upC 52 0 [53, 36, 20] (by decide)),⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.sepC 53 (by decide)),⟨(m.upC 53 0 [52, 55, 49] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩⟩,⟨(m.upC 53 0 [55, 49, 37] (by decide)),⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [49, 37, 21] (by decide)),⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [61, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩,⟨(m.upC 54 0 [55, 52, 62] (by decide)),⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 0 [55, 50, 22] (by decide)),⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.upC 54 1 [52, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))⟩⟩,⟨(m.sepC 55 (by decide)),⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.upC 55 0 [54, 39, 23] (by decide))⟩⟩⟩,⟨⟨(m.upC 55 0 [51, 39, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [51, 63, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 56 0 (by decide)),⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩,⟨(m.upC 56 0 [57, 60] (by decide)),⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [58, 48] (by decide)),⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩,⟨(m.upC 56 1 [57, 48] (by decide)),⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [58, 48] (by decide)),⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [48, 24] (by decide)),⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩,⟨(m.upC 58 0 [59, 56, 50] (by decide)),⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),⟨(m.upC 59 1 [58, 63, 51] (by decide)),(m.upC 59 1 [58, 63, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 59 1 [63, 51, 43] (by decide)),⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)),⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩,⟨(m.upC 60 1 [61, 56, 28] (by decide)),⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 61 1 [63, 57, 45] (by decide)),⟨(m.upC 61 1 [63, 53, 29] (by decide)),(m.upC 61 1 [63, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩,⟨(m.sepC 63 (by decide)),⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 31] (by decide)),⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.upC 63 0 [55, 47, 31] (by decide)),⟨(m.upC 63 1 [62, 61, 59] (by decide)),(m.upC 63 1 [62, 61, 55] (by decide))⟩⟩,⟨(m.upC 63 1 [62, 61, 47] (by decide)),⟨(m.upC 63 1 [62, 55, 47] (by decide)),(m.upC 63 1 [61, 59, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 1 [61, 59, 47] (by decide)),⟨(m.upC 63 1 [61, 55, 47] (by decide)),(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 0 2 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩⟩,⟨(m.conC 3 (by decide)),⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩,⟨⟨(m.conC 7 (by decide)),⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 3 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 3 1 (by decide)),⟨(m.bitC 6 0 (by decide)),(m.bitC 6 1 (by decide))⟩⟩,⟨(m.bitC 6 5 (by decide)),⟨(m.bitC 7 3 (by decide)),(m.bitC 11 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 11 4 (by decide)),⟨(m.bitC 13 1 (by decide)),(m.bitC 13 4 (by decide))⟩⟩,⟨⟨(m.bitC 14 4 (by decide)),(m.bitC 17 0 (by decide))⟩,⟨(m.bitC 17 5 (by decide)),(m.bitC 20 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 20 5 (by decide)),⟨(m.bitC 21 1 (by decide)),(m.bitC 22 0 (by decide))⟩⟩,⟨(m.bitC 22 1 (by decide)),⟨(m.bitC 22 5 (by decide)),(m.bitC 25 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 25 1 (by decide)),⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩⟩,⟨⟨(m.bitC 25 4 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 28 3 (by decide)),⟨(m.bitC 28 4 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨(m.bitC 31 0 (by decide)),⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 31 3 (by decide)),⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.bitC 33 2 (by decide))⟩,⟨(m.bitC 33 5 (by decide)),(m.bitC 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 34 1 (by decide)),⟨(m.bitC 34 2 (by decide)),(m.bitC 34 4 (by decide))⟩⟩,⟨(m.bitC 34 5 (by decide)),⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 5 (by decide)),⟨(m.bitC 40 3 (by decide)),(m.bitC 40 5 (by decide))⟩⟩,⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 4 (by decide))⟩,⟨(m.bitC 43 0 (by decide)),(m.bitC 43 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 44 5 (by decide)),⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩⟩,⟨(m.bitC 46 3 (by decide)),⟨(m.bitC 46 4 (by decide)),(m.conC 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 46 5 (by decide)),⟨(m.bitC 47 0 (by decide)),(m.bitC 47 2 (by decide))⟩⟩,⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 49 3 (by decide)),⟨(m.bitC 51 4 (by decide)),(m.bitC 52 3 (by decide))⟩⟩,⟨(m.bitC 54 4 (by decide)),⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩⟩,⟨⟨(m.bitC 56 0 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩,⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.bitC 59 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.conC 0 (by decide)),⟨(m.conC 1 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨(m.bitC 62 0 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 62 5 (by decide)),⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩,⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 0 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 26 0 (by decide)),⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩⟩,⟨(m.pairC 2 0 55 0 (by decide)),⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 26 0 (by decide)),⟨(m.pairC 4 1 26 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 7 0 14 0 (by decide)),⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩,⟨(m.pairC 7 0 26 0 (by decide)),⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 62 0 (by decide)),⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩,⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 62 0 (by decide)),⟨(m.pairC 14 0 19 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩,⟨(m.pairC 14 0 26 0 (by decide)),⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 62 0 (by decide)),⟨(m.pairC 19 0 26 0 (by decide)),(m.pairC 19 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 26 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 22 0 55 0 (by decide)),⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 26 0 38 0 (by decide))⟩⟩,⟨(m.pairC 26 0 38 1 (by decide)),⟨(m.pairC 26 0 41 0 (by decide)),(m.pairC 26 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 26 0 49 0 (by decide)),⟨(m.pairC 26 0 55 0 (by decide)),(m.pairC 26 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 62 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩,⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 62 0 (by decide)),⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩,⟨(m.pairC 41 0 55 0 (by decide)),⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 47 0 55 0 (by decide)),⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩,⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,151736094461962,81369497767947,327692318838796,362876690927629,433245435105294,433247582588944,59379265671187,182526178594836,332092513292309,340888606314518,340889143185432,393666775060505,94567933251610,376077273894939,393669996810268,393671070552093,19596021790,27651706911,27649085472,62015180834,53959954467,62015639588,62013018149,195732667797543,230917039886376,230921334984745,230917037920298,512428528144428,459649820430381,398961164933269543421546544,58794086449,63089053746,55033827379,63089512500,63086891061,34536232497912903700535,169343313154104,486040249208889,521224621297722,459650894303291,450852653797436,486039173369917,21745864767,25503961153,29798928451,21206896709,408630210234900743977504838,208931102888007,490440443531336,490439904563275,208931639627852,208931637792845,490441517404238,486042933760079,486042931925072,490440978436177,230925093933138,244119770468435,525629111111764,512434432610389,525628572143702,239722258862167,244120305373272,525630184984665,521231599505498,525629646016603,31947657308,33021399133,31408623710,33021464671,31947067488,31946543201,31945494626,33020809315,33019236452,26576785509,22281818214,3664450022650534889795930886247,66311589992,67385331817,65774129258,65773604971,67385397356,66311000173,66310475886,66309427311,67384742000,67384217713,67383169138,60941766771,60940718196,302267762492004626020765813,266113224183926,266113223659639,266113222611064,257312834621561,257308539654266,556419732115579,547622564827260,547622564302973,556418657849470,556418657325183,538822176313472,279308438048897,266113761120386,266113760596099,279307900653700,279307900129413,547623101763718,547623101239431,279308974002314,279308972953739,270508584964236,270504289996941,560818852565134,556420268658831,556420268134544,556420267085969,560818314645650,552017925607571,30507002302834934255472677865918614,379611858025047785011482776,25962752060549764298613802255945882,25962752060549764190503218990452892,3723878398533908715133967536286,33945864616760112255137,2416744296976998188237481873571,295012731564574974149791909,3723878398533908730519345598630,25962752021863400147132925538177191,25962752021863252519119547878772904,2047355393945470920762701143535250233823412,3367337155829698736959615799477,311907879299243541086212290,23909610725211147210947,2416152773,4026765511,6174249160,10469216457,36780085451,38390698189,40538181839,44833149137,4026896595,11543089365,37853958359,38390829273,41612054747,45907022045,129756600832222,116561923903711,116561923379424,411265404080353,411265403556066,391704363136410020340699363,391706724319651455163306212,33650680691584670011621,33650680691583862575334,394124871286943072905269479,33945864629959086248168,472847183614185,481643276636394,468448598135019,481643813507308,481642737668333,235322603573486,508035851194607,516831944216816,503637265715441,25962752060549764190503219527389427,25962752079892577304348280902127861,25962752060549764262585005237047543,25962752079897299832976133247766777,11463971552268267964139768915738638852064973068,101210296598,3060342537476908874384986083607,10299139368726574168233144899210128383423354008161477366073,1677082984009473337116014682266613420593470,162184964318841223402590282531223572801,110874169666,86178107715,3179177518985515584926566912324,3050428136091370625695794991429,220047817025446136090661192,37635807919851809476938,379619974628471217820340556,93181881081063554290827707446968378520659747344719,305892768649057683332469073,302263925118842116449866068,19797899952565706490440786109403479,111947714904,90257271913152769368922349316615224684194306855269,51629088899282090330731331624606808498557731363752441962992096,310730390442951855835976162,86177911268,3060342529211794655077980967397,11329998281083292239791368391295503768002073063,110337102312,111947911658,102821106155,3793195778471064201276532003308,110876398061,3179170265135377921183988191726,4587543794228774538012449147513290758250229338684662517628279911896848593684411048654302415407040302875808252,116930078311301161938642392772403924534225459155455]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 382661398619263078700235151199782193444551272782226126738960787404830194295406079819461872446312876843371772238110572491309912226154537625891490139819243853193556858828729865699551816667253824522596329986714368237569251652993973917968488605538005537816179391059129132393560948742050971405042080212608585602938791469005640323447981946631066196421200356675742129419027125767948286233568545373769258173546445892254959225766277685498748113922706952347645906310096547639722991953015526940358186907508972981537086845056555710021885956454786718654567576502537645490612476652926781364532425210526666594523603643580181247753679148596369119211486828407935896470111970057251712197407705505061906551269880640185790815464200371271947211452307709294745262315394445931193495270249043625496000212816967379968089713947862985373522045251911270936288327859601852640544032156025949202106668698257658554829545914115417441079803855622229575608480376921955684158036348067087179278280076958909531684649135160658860108478009314711510738823568420301685712625012167358073511357105096502147285198815577075194339271933324630506958797220407744983152244020808084741796953986312996161684705682216341598247726327954946356975829643221402939046704278781817264265926028695728013057367012736043569992437527080633788093941022374146431047634058225709104509667083546117331477996929076277670780872873083509314084023301957531205696120013977883694662876972659594833154104877918256149509893947959199716139661568537624845460133642100132366761975388283922739485329447784311156552370243146219763339854466228042522111582136501515659332637436494080698590667010031640824795451380450679064221193842258194517215985887121464832922999274336233123059461020722791927498870601522441522678030074212842823654853715807919140015580213152654962403794635041528707684136674894765380649497920014100909239306011957600218794919171285601060609714038312678462825569362309594336185907210348740053014789142340511460205764505743380025734499527898386754784121259282061349191504616340479053034472959339384591477960451989593395441734251182984928508357187885672896627615741158027513900787848029955691292509905169271099043272848315679264003747669348321536957468828019813999255172516220629592068591925081306584539564767405092130003527724632966528400298054863367482945896282097681062305750847867980570428730571716501652076637922367988220944516481988336543089559660674309114233374348707855496097571233503571281332710589399504574494920728321212502215017811127655221400708653185596733214718218995237474557993878675273225383963564999093306518275603829569786905207376652392504585466852047760899724322028841798903096901382469690179963536986824406667437841447446983419267808788354934694728159789480736593982231526227221323357469501570964742675371777849593666630240427025310958209751379357911261359784837546266416564239153172712669423386797939581377444578509129208198469884130557045996255706071184387872619088573024199485063588890491975965087572330364666074548204294575918319409103511179778632761488869629160793448280170383761974118134384226772769569805234216155270470716491666722154932660478459543648167554442458527929246890199244265589108926298731684608410653853273953591260842026474914341461620092005128342815011024133587109233733941397603082591176417340420541925505078621675774452493708304341817096585941466521165416517141539240837581511865183996483981265121262426872551240566891947702454557109758551482151575191918478609100898501444735228870720019716514925319448908011377833465010324774801304449709112771986638503674975983374063648638839312664563694280748939717757858240568488072956015573693208162880780490583100188778994007109395194687861999797250)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [1399406601705811616492400286812954677154461,6302379016025645792325602004956768523960241554177370526367,29856974723800339790458176694391468,25070326037989090763931326180463281,25475964284228668315065503156441780,461828554846805744978694838,461828554846755158853522104,473913975381508598435877625,763345969816034519142784738221730745060093661128889095,494455678061052546466845449,362213089491720272475294401758472852007816082185458458,115708039963,2297839181240535331792960918300,23041778044314926414897535674815262,2367220645020199975997378335653,295012731600610359648588722,2060145022143449308805405742003,117296390357397353511685126152612004619517305623480,2139382855178826834701491671993,422945496262918883989797132584710322665142279201078427511509914570,4139826251733796529282320438219,6081672716454132204248939937969720495175095333332641649618,1852898706543266461853703845807036073802651117612413189888668464293363117643273215]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 156099392381479080094099525182365999983481705098161730439021336863079155485028357387554169437863128391832032333086030462877820610126830892084293331535399376400989428603055287692356364209989096872328833385616057897779106590794714988390221249253721893611335915737732011029242229708597858599680052846602013869560992054497296194302205272777157925370771904442213721649851731812214267037022174701573721075764493699810349783306241852528854720877821846664576452430663410687075691184961427165028084642335097642650753957695106427251440700931102450417560646813168718351600565819981544656100759111926464720100417453621265633669548113877001441671358206516383252037710259573453229362558619963247786914186942411273277287806575983359700784021681309884918644473638420280022616627070555723188800958253818788155287275446164865468944714172750778799152775233841322951640600370375919302737225138673601089261153676547093689753241532307595114937576392218241001456303231385033295077784323223798310032894734466478126884451260558446083736317468203121997205933970484470482150976569645351007962999709713063693699520443402683491190225533190260217308739149246427930275998323281497229294605366342788765251670595297875464056161089707302264473990963864114255288143325879858174913129260919409463253086049002036017634577503566520947905267075563714960229743051813771833167822123928188388407053284986814245193065290962998850242588511159830239414548845923338096440653505259498884948240242868665763315596697006654038526755414455315796537944143106183234386492466341063164828663344414933965672425536566323326824986772073623672264143082649933731719751548749959908489924574944819425841331748731663474101154515068077285073677532193728281215314361072073007273686403877413234408819637885952679754555177733960473563101018966356922708643790475371210899155834885455072651456817464520056381053197549944004346013187747598616171626025504341246680974539104655855014851299292096961767186194864071241494238418959504682851140930682062527593683733477691629878517405621665276659866826656015504496542277502208299753186395696996677503254343787865054450148749846771031648150259658530652743533812619529005224628307025978661454934466170113633699907528657191086598625268198506324547583212818286337174159712112831208649708267596252371168235156319111396924794359885737386982619896610467668459663254524044987585975638880647838688922911415008523697306364345486618398045045761554572110352493241129797573454002399906675984530968832554929047069144045477342233709292011576584933232764709321099769812677076337846985404107883944276451586405389177521710145845675437565284062758327108896279601163504640410754681912242397302627678195162287156355339057099044047495063664588597124984172337172109010372963629066714744332893123318612599862333959089634887819356450651694588161069928904592884490440826099170534657056840242099779374039556)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [113021457455,116243076190,301056917940763964056212709,24989077512599129068293972283921642,51629088899279897141676705369612621957763406589951536027047245,85080409585215455019622469322819802452,36750364204313751000407,461828554846805749273662809,295010370147117758516139355,85080409585223917500413821525277939036,278084965896596592349353310,3050355591687630447788254074209,85080896343200216257398988732896515430,113023685991,26123706470962144220521,696979375635865440794415236090395668845932,66464969889521584183671066191439467888,478750269027835068952155505,484784271504135513069196659,2198811231504886504404969624949,3783299521305122794240196154742,2466236504464184582819367490936,470277161668759962972722554,67797605706495997883648211980384343422,3723877189608053071708579173761,111948764546,301056475002715806500066692,3050424501049752422387882792325,284130628156466261864093062,46773449806549502104435078530350984275945695024526,301049833544228748418880911,696982703330274003277621201394617241900432,297430878405763610013013395,3050428136091370625695795516820,3169281252668854067275066938773,1733320387077744297390018794902,26043228021892487421968038046602653,302266581756288516842919326,3050406367162458202950262494624,25475914766626949163754738743678370,3179170265135377921183987668387,301058836456188620449813925,24989077542822864908519858592585126,70456386216624323759461067773664433578,111946929579,372358007887384040822150573,43204940494870398008804077117526119855,115170383280,461828554846790351815906738,3367340786149004507199608329651,3050356800613450082208637425077,24177890131257704209623073411110328,3109892780192018727675566036409,30992789678531565930457468298040763,30506011840789780536677421177148861,479948568225676996370372031,30506011848043778176238361639556546,3050483751550022149209778099651,70452816175774495827795735522111002054,101210691015,479958604479581744309409225,70457359891139638563532955323616925132,110873777613,696975387951878086046353748768250269406670,3060266366442401038075685770703,631607277945756658586032111525664624612816,115168024017,696982703006230821012279327862065770960338,301058836672297609680688596,4248764971648702732978275489237,3783299521304960605267365434839,114097165784,115168155097,691534197451419366315262964140858274223580,195868859424670205243168221,287750321236822341767763422,29856974740725743914825768682165728,3109858930269051490465220040162,115169990115,84567299556,379621450313938518376617445,285334240503053957113157095,25962752060549764298615999131325928,25962752060549764298616000473765354,253892933046530587658666959617190630891,102821303788,696979375635865440794415236090395400508910,3783299521305122770042350048751,2080014525801965732134944946546010033034736,2466271570988042082564615312881,25962752089563983969367094224262643,25962752021863695313034906650449396,25962752096817538850997489246410230,111947453943,162184964378319173067663356096038966776,3109852885197285618142229108217,3050424501787622185336264857082,114094020091,113020540412,253900692985116129179112958,24339961177118580614623371664201215]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 155573986887859793942328238203274670655700347748853005171017555927303868249972386806328239037685752940954741096526504313146867383391514936426259374558347781632628976325663555143067491517233694709171617318809294217322618475650944242223303744196350588985140718696394109123202306829198245416410743578381796541574866173873751928484371811983146692498798111693992354416714313516760545862849759412384690296414020480158685928464600184000225296224172405328786221105417922777878209327347760622718028259402822737882980643034654220911915228110446462263682545072420303820858915901359129659976456787984653716280251994675173335705945718349711631305415250938628253695711913439025719802467457540043111048945166050638243298086724041186660995604313747477731128576463508560797168377513781263347081315600220351448667090254045727679115387022531050304148606073569406351581676688349850695655005762482926847611201743279960050452518730672323216766093383127310483227132997049982021198768830787967147213986920534048168805879068774843858473464711680813567379047853064107906414544716055668707604386752904696696297354765019179497065914949437477696811739673002136810560030255197946515863802818937172649203145391677302998681841656282086657062295948791022150707917310980934250549375051630314156304056800483913335221829779239501893328161860266193914440349358566398770812284280845471036237301135282242998340397851061292202409015730631264434118393351419369971844548076245198048783003371159571250042929108072047314678685311062268104776034541462997524433866145436296155667842295988404657840982217699551444532358600930341874753839435952385122343376257765207036063249177027179071337408737723906982342116743340527816274717053476083112784488504799615470413155163086322104838712132208740226945553116421831175299454550434633889663180003274683262413150271094593195890888983867618756501677278267713595084386818482827723050442622467236907276697322928497943087689569964609088990509976772285225004883296888616336361289339097838464436921897680085430588247548626270814889585503117179265387095102582118874271429308592467155194917400768997168734369057475526088752356866270386511243756099701998786648124100219434114833781741854440227485628283565324510887804103464503018831681542224831331863876926756233075154897177702973633764400623656219102225434893484745037967830866166345219417617351795503516814350087290766911443302873915321285215733965008058980216948671261299653695045142660680095369045231479841525590211124364215447142859732422372918114905884073125154784596065040808759285181978014311361111952514795965528179890997894262191328307155249734587266732227705795583900051898072808461396137568118608409115152333356477622461464183907822580574601863811169096103310894353188801017027518857379650668045656059847488013188130663702902170485353342200748450564238198067106830294807846263992245756698179335857163755080265216948302698207938515815431664982650174514817259325550564698566967885560913812969510804469543416378497329147676398674078065789795450077085734289931825442002357573516695683438534225834786719443112231552196263829410870109459771271730168413138217658921814673398559878126447916281509668436712940085474331292762591864539565694605391730697415592919976)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [24339961177119318538449306784011776,461828554846790343225611777,249922448552422044946299815446302037509,29856974723799011120428926998320647,3179184781248341435964895008271,5397335743342004957008384139956039195459458578,25962752021863695313052503131985427,305895129976429694563030550,305893801864919384413312536,34831632655246777521690,3050424501049698372594478257692,111949288989,301057360662648111433389598,489630011036498777707058720,32470161148251430589992,696973397761173752458366480077895551161899,84415795448678549124518348053125010988,454574999821002989960435246,379620269776376397172643375,3783299521304906568672933287474,114096772660,3793203032468739769020022003253,37487062844420294121014,295011108088938300936132151,26861378024972473800251,307094017812561587560486460,168831428945065226755993838388822873665,32321614270791040505412,270826244341085788651361862,470287197922664710911759944,3723878398533872701722326570569,33060384698677232178763,2466254643221815541284275426892,2515784337298990773605037184590,2515784337298990668049773434448,301058983453612274676864593,278084522940498861035820627,2377115705658155273133265458772,2377115705658155233540646311511,2278072040624486938961631712856,30108185147923100735065,32174472685761461818971,34535655966782998517340,33945288098829181195869,34535655962384952006239,30107896891158669956704,31584104822205691008609,442483380261475680100226658,319167042423477278177629795,423142632894712303955416676,423138205676134613663028837,372364058473490014717515366,379621450313938522672109159,3723878398533908715125376587368,493256788495342665231177321,493257378863210619048629866,493255017607924786206938731,483583611051007752809289324,4278468278593876283036271449709,4090301396164705704361229620847,115168220786,113023030899,104430278260,475112864947218479671547510,475123491568991181428037240,106579531385,106580186746,108727867003,109798987388,109799708285,282920816586825333967885951,282920816586825330209789568,282920816586825338262853249,282920816586825332357273218,282920816586825340410336899,34536232493508948858500,2515777080644479543923351164549,2317694585100622553639691163270,2377127796244516953130891155079,2317687329479273146859991602824,34682797512225863112330,4863988760683452045,4863953572553266832,4863988756925355667,26861594224145819440790,26861305962983342151321,26861594193359493863068,424348016777308802272925342,522736861222880464553241431856947595974303,307094017812561588903417504,2080038451905889861829583647234448985888418,278084522940498869894190755,2525695107773648276458404779685,34240472021809630516904,34240327906621554661034,32174472685761461917356,27156778182317086840494,156867889997223168094252719378936829616,25962752089563983969364895201007282,32764300128355721909941,2416739461273719729718365951670,85080896313483610685307660605617280697,373576969906822835255121594,2416730997464582686614689027775,3842681951956134581177951196864,32616654085183168976581,3109858921414632362678089488070,2337514919485481402737951381191,26043881727984345999176293940336333,27599608148458812937935,3050424501049698372588841572050,26043881727981984815934859117729496,1125473186273193690495435806302118689965776031868655324,2307797108824745428883355670240,275661947511497510402856673,280497946928776285614544610,37045314008291889780452,10527198674531214393303075939784942072429745899,295012731672674566862411500,297428516934256610371114733,15173045020098098819350955460073201,2159214076980512723448901605109,10304662541236600580203819610642167,20690504250582622887026122622179064,28042438110221288937213,3549179592655148799,227305653569584767202825985,25962752021863400093072132722431746,272040040677724198036313859,17363723544839014147705009826633476,2357324384901662488107598419717,14929656121781454110424799922886408,2003698232086028091747653624291021519001354,2416720116099134423836301367051,3050424501049752422387882268429,29856964820279730287453196325000977,301058541308287839143499539,2515764992124459475738423924500,461828407020607583086941975,3050424501049698372593137063706,301057360770741099560048411,696975390548056228293004827296912768931615,4050661917871631396599383660321,3050424501049698372587767830306,18243686561005654557808087485114705637470836519,1065681701128784267321395332142932783121537472054204206,388084079850297963568535343,20203587747834056051599560899499824,2515784337298990668047894386481,23909772878988867475250,493260478438632557954406196,1383073708244919693518825412260563230988087,3723877189608053051911195858745,696975391846130435672271264922239427548987,2227012519653604516969650643044061765900092,20284568800803837126079475362961215,85080895838114635599865756829499791169,33059303711606328694595,10527215014066920793875191635034399445855442760,229723357652873638582654798,2515764992124333304572865615695,25962752060549764298615998326019921,1802636566058884298466207143763,2060145022143431281212756727636,44214974365898902536844484252674918008472383723350,3050406367162404153156858976087,1355848464654430051047195619345174988789593,3050387024349290319090063021914,3050387024349290319090063152988,297428369414349415783274336,28558890586300848794977315641628513,2297892374567020304221400700772,244588336937372382973137612716209870708,238184952586128548187150197,25962742176372263129407868882032505,188755243625473333767035448267299755898,272040631477986096472168318,212694653870081251430629978591428777857,37488107906035924113284,29856974740725743968868964479965062,2466258269556552562587142395784,20203389670174215473067801991387020,20852822964247396924877779189241743,165508034338014074766343396832508057491,2377054043947056028433671002007,718433657341229007581620692726133131734822098745104281,85080490189924980418096507144166086554,3723878398533872664338930374560,478752777568851908727478178,3169263123504034417097611057060,36601078573765005842354,2268149173217337386396398688180,11151407181958336186800365719537129890543671225,3723878398533818590357076350907,3109912127876189892110710282172,15416473566350498960768513977292735,27585225980556892053241351174395840,32616690140372225660866,30698553024673011177412,3050406367162404153155515979717,61149356139072222536005628373580421062,37340443892473248225223,2545486433547042891815905335241,1802636564730628653166572017610,308308554216915279507199947,302264220284781502705276876,372357417537512892522469325,272040041236183747312162766,513811036672437910421018575,291384329711228145885452242,2951402603913293970901254084563,4209143639198070324804252407764,3050430545678742395942117087189,3783298311641415384663353432022,165508034338067274143558590414060197847,10304553583165017636569135665092568,8600633083084024112648552952436697,33831970449157917228006705197619162,5274040587752291319977939710023643,10385792185695245956060604315506653,85080896363065285472934564519535351774,128617809089700860333219428829049656055407378110435,1248182324174529051580930222212465619796093981994129380,60664682252001687756168255950697324383790985523155014730848238,4961077789709088819756410569849516814822457746616255908024007530780655,305890702577699229794441200,305892915610443749014706161,3179183572322485750752964515826,2466238922018766147526603741174,211586961295173613380835319,276871612173775768615229433,2297839181240535281210862245882,305886274782577213576648700,92815345891392464272113269398082429952221893040126,2060175245436513613930310342655]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 2613892150064338886054834105391720680152228048178697989431443660960494709845426389567183590074258645551312278497966770144970650502021058422037152290437957305720179395689142563647515544806867648244095119718921992208967013525246089969294133304398415966388449128421189491392951053072241051180871657351360393690961869067272858926563563194755512519257518528717327705407290458474434924058829188623149961076681657655644300747711866682622886187744723801933620581907783800300921473323526522209829864267938953208648086147355007305132967721101755226713907868287186047632280447800626628424492230009971566814390416545874341248155933130803858570214530667115202839416092408727779162554470144715693726815944735563896648960228288586372095902908326210957618644426543113831257731562839925272021071817390004386663091704835777165021742604037470845171451845357045713481207174925521647120594795619474959435437525375608554965663861556698579424910681094173439179663727870328700039318837789084190936245150535390000120387256418264685531852953933790780557079811490283689837456537561571444974585501202680249206090724009934627853131664049071938204924526793619381353544703788165500173273861336588445763087256484522607752114563764825157089710557206501223678718382707613558189919619087721843290395549802815544747002425809494581561478418923461680841177131363615905799078131128521885192256592195057637930283707787325644623711964044757941066021526444053376921313933397044296975219156243728616758007722718216667798559908840802864468882092105261305997731449360113044967976111988681620219696149623409864618171184792103818847387713190320228777766625761125892667763691197162873408691968588499230548308204756395686586151420701886902383588146986097294602065047628508711227353721803758462290948795292152742132876684063961431613914357332480818326808160454260112309116961857616049839936605903396430261589588254923599750030587166545907262420071223036484184940862415388386312076218307790013022224028522089128489678638669877636585093412516566513936432052532181805195573104196856773977481168924423512286503524685148862568875767449793693180192872347608106560434908311750058845398268421991773523725726184537542865719717834089893504681606301621806284067956131529855891126784532873039114469604943202972704380633799452666681805748684970481279034879923737569469066331598292558963394072177297488162795456734872922622529446016431143491771756158583121196423465970610881041602246234363617273580378472574412345977953744385919439414368239439396037453817785562090561230905554045485228508232956873485941243786668852176989662638184681623612046047690061645810601982256231784379509019258084113471379018552336980968967145723340759614163065063031030332017997373100479906868734148208013440666661830823277877673055670352420501428675299195274738604812045404062448969924838406769350254278589660519024881002472967302221954125367383735880420240674869725814031966059189982637811110160694124178802530075574530000900788540147801362434493965625518170145604724399990140974038212805393164286118026034961649352001213070320780354149190544584468811004417729634871561086720681345915391730597510384937334506375301626385993918987281031526357606132255012109922884558148186181796387445879221799132669334355489595270255481214049254158552582379441296205400601285464653136790098638607546856200103399536415841463558599466065615848573302732770694581004442512156367791854299808137415285985415135182036758000804397289928466115040508517187300013548978315036811523396919551063472187428475430077025046272380764526749927982614886707303870556519955137595633282409539320808250541537686288484091420874702427439245844779860591942127120454710368015691388166092152738419252781716767948914353690550925347018201235762841090391732055548937934247932668233976162063363270098141792988966309300776323191934644713639370053883312341572206688933930434641654680002253890661270285708307292510546735336909959110379921006516406509702480944)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1383067065512405383348055494694317602838530,165507790483617658663402647245735794691,117296390357397353511685133406609644165061383100420,120972892192695228624293074175287564315,204718312636734182500268480424794036264,9902565447515928530376790360522188811409233963,461847149182795861154797617,2416730997464690779602815686706,2505874764828293120124231489873,3464769504581700344649067828053692510003652843291502650979881069582674,139587679539010991618061380283449617961382667721043,305894244640800547561445717,25962752021863695295038106232691030,379621450422038109479049562,35420883443539787684190,35130401162714250326662263813970271,156867889997223168094252725978422516065,372367009952535204732901733,1328615239042711351140453911053955111786856,14929656121781454110374215408589162,2525695107773648283055474547051,25975898278440523241837,1842265156787323341012868405614,1306833179064180500348644995539117239114097,93911472070385992940322011579552834301023569516916,165508034357877941549583518699970304373,3050424501787622185336264333687,22433835080338885351801,290169058301530614695238011,35421784130494945859965,168827534217347835416743207786672626046,1306841153458658967574555208845756763347329,3179184777706134175465432160642,2515714207644918164731111086468,307103760629918017554520454,290175846847588086878771591,10526975424040180452005828768663254702357158282,696982702843971547809843369277776825293199,11107110607826284781972492632403824340811585938,3114369201039297802521342525196534609117524817302889109938,380172021611242407534343569970280103652041603674216883,85078462147038648756967722251363064246,37549733305516216919355087254947757763032488670834185838087652401700084163,18498547963760391418614599689312709,225993748172820101457336099659630549447,11106936357996330567418567292854286210001738187,305885831898583260891945420,2515764992124459405361358248397,165508034338014075356729279183761119694,3119763651097492908270991448527,380830377106427428381628880,85080896392756504340539633194451147229,85080895838114635599865763428180498911,2525699946428766116524559079905,5149955419769240585567090615799137901903304780357074442437162394917358,285334240503053958723574255,85080409377227021309897257387905948149,4129948118122900742873496066551,28396621405951763960486484759190008,85080409446566170472139975737039690234,168166814897702321849264421829745515003,3723878398533872686337485445629,9991888207700448399218985484857600946503326207]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 20717901135751563432729491210380430082197021172314032620228191864486528189484956686507469400721121555607090590375575270590806233589637928444415391214780866640595090960530408049161239098730469325188355930652407537600760650853743635233627983563230535453179080584131814289291637868084764327634363741602633197279631985327784228108534365139551940263959299848043776313060567657923562739270439729563562242403425597011210776322889235970352693421547169242147966305138951607812562388104967704895462480488803486185431262312538929264738621314879612369599724140635628868755090995665897382107772677103783899184300714333511841961887994547520456356492417281628741758703154406846281351937897414916127522168148199208409886173714668645252950199957224006233650356003397734641472418157024749048210516271596055917785102709599229928824252263739255313982745411448256970489721099491299178855889285637970446210840530201347638210225662132955163907945720436593603133737517653919400215382779984336091685140263087692275352063572895962105976767868047696113793842463829544537161192219228271874233126655428218473072538514727028658303649901086681917824569392754022526117743464570531693614221430136132326355960534522133948654260083641637653930054308157012128999606222770847995896454487069274004566174608696160436776071418194730556674338525149560538394779378524148775330575708530220567892594204799508504796335887183058639514169308236675514438235913405219361997116056729632690989531341708519683748411499288792793180455718201744053943821526320715432270271101500059830861203900990068648297681591047618155072267327015850046223409434021621850738051230907614678553070137498197793200566817640293803960078921715541586399769646508640606690307785707646158696478874522393868614109672283613102736821541483500399176653019019059916757522450319469044090070523003174902127218615248372978019606896227687338627314782665050332126710109625304436659935921828517403324859701030504212927166197735812912343249994193467184925045802934993965023690371768127564616364594015151786719279795490042486442856497011338763088316573375949373584479440300129632578305414838708859436910315843701796601375168881188564879844041574374582617259602503303920631826853554425084354248108997523946121015221385677927954682621971564330238887000180868020860832032957040392794601606001452253225504192601175745236336522920363051221582442578934498784333892593224922832585131090224879044746688157921557806169893037523567385632512645125449185344724465791749200167436535781035701587538878673015854921084202413146674733608126235605387997888685039377608142250803069106085686148042225952003881888505552468268171950079749787637029990561024163641337081314849402457478495448100613352323493995823220400563935095656432086462421970829404271828438575554385097745040241939053166504364380961062209326347601758165506657956331939641354055441190718458385558116880708554626350699430197489421117773866899081218108656114311401846979999705139725841930527014555324876858370336272811470511548209455736988850041441952922324829776613397562219103977676058189238568184482624547566591334469252418590206170462538369673931637614984823864)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3644650234838854561046080100865,990972705939005495668910945663446170081794,85080895838117053451504992681966082566,3109815400085126236027799640584,164656013372969767307606119586364665391005061747366879911830698249994379663916,299507543555536844555910848804709915858120825898652336316341557822,3050387024349236269293706844736,307607415238879353964137866187615228856953782145113442362986790030224423852610,310731276337077914300848707,345601030577178301422521964475443101252967293718889155842343508401231581354575,2773169452988929417928004311635,3783299521305122741461758974550,17039772999334722879350224727990971728993458775,15701080468230212646199895975885553685433948760,10304583293725074879822016734468700,4209143639198070324807473797725,9220037974896929349874073808714305998452962096979770481246,2453565796807080487122184922924187472843051312337200999709978606639737,4463007189946082872608846560779767086978835646911191652994,1377619889185985844709109889268036293827204,11107110613143602472762827743353700838507485830,166171431005100277556888149540350040711,696978715322154330954464206320450073664136,210374345297958748374375049,20528175646692177311374811869158027,990970050079479301606182272353051282119309,3892303515982011415768521120398,3852689434724879246971749145231,3971531678496275753362065070736,3922014084599715015305992018577,3892303523656865888708413037202,4050759841010540090955609021075,3931917597239143584565293095572,18243686604871395363286530539244170796186409621,990972708859989429932058085208844562209430,33183824674380810056619835095456407,18243686604871395769335699423293316441055632025,10225355039473370375061999225942712136232381220286539897498,40641149342157115279616911116985621010403380133584075663379050521184836253,1053657188334801727607673143989276171365651561163463326,990972709833663945243910389796644459846303,3922014087108256032145767340704,51629088899272224079642088102646837227284354317053662285699745,168165272978969400483782692774018194085,20528215261982803525615111791057574,56377825827973983312551,1802649865275917742887087381161,25962752060549764244564007510252203,1377619889185985844709109889261436808141485,233954512971087010327701327562836810414,3109849250008075445636906457788,2337458099824367543779434044111,2337514919485463383940321647312,2786585491420069021539846130763552932407317361170917294010579590664757480679152342,4960929694298929944140249448499316103368417856724784831150989590534916,11151646763342011322808565564263062327235648269,9220175660043179030473204348756089537725951694070435945231,64482852036075087089817425916139774431399509096230525010647828,66503365060493855969214410439950363812606723169054,422945898585959112397810612339055389269808102846736287048588499744,696975390548056225875153188067653077048097,1383023194335300045155510359189676168485672,85080896392745624008163101531878464300,8118130106725354925127406955185882530178079536,25962752079892577376419072032873265,25962752096824622490822376517245755,1377619889023805804504891527509827036388176,373576821323964963605519195,86236982700963735543912806904997504099401747602336,2020527313223504645978260413345,7871441898569571663513580794668763466310486766266488134583,422945496434477560237407537884322037459490087624022696816716716995,11463851753598709330141799939180764572199623620,19797771191084108389419050781285317,706453362241693431178753637141210971150195979210922950,14273467925026873834339537360061035057260272584,1383056430633753804628823930685582946802634,6228807255615748338992417467839758602729732900709310602195,718443521941997772196972542655694037826272967744232414,2466271568626570575576516303849,634615438923799593759022649185732679573082224783137775,10527225895789311871264671033860282227871128570,312790855072632102164735795765713570708448528217107175215764297112915353872569881692865548397251077587125994206960639]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 45967067446946040939316649898931944690910678048889003473419513815928799799735066397713924072500220063123586721270083427001766029076116499315475594361781473861983104503189670226230625401108932555792102187010703416633725624296914028038626604575392638352214851001165512990353230111790060510748959432427130499349018320931714467726519296474988393462652451104651724710667113379261553003215278335966692821875308729339308762786904822280057276208389411024835114271128545255970271161358238785877741758849864060813619289596720874016257519510313172595145810108020757021669422679989511108989713436667249278773797870084365154311816398055416722017548402212833898444195311223723721982519588117850286899731181374536596021550813068702247241989099542311608479281777334436037207702013462606991783489329169412506491813991701447495552711463373717072000959522669968180009195058521227987181858093423148044538241302923977038684473668992370873938146654272400824907985011950092187502193752027171224580872727656391327167630920580716062916767810799295637156069717837731061364558540957610058810595591818924752610794105553964480203744556596630902051155775274003615259549574958708824385247390748043020973405497306645403260963033925171663443445660985774494722228790245777384883057313806400648565894201013953614292686686459048009126311823378523854692727483313293079186616917769395606599899165236649708466702995709808202459629066821377270112407218972807611969889865520133546935131928641092541857729202528439123556960597847870191747881881348310012732003104553585300819108972102010431670902423773020632555925907495345656762609796006459519953247938604455493025497424310027045084497692670928326816285107433544814430800106725227718366942711660483642532312516652944663950119112200212063725920098001838504186832573862129721791699022880692228969702167391743295406805172384179537839495702038387525176102300067157113655165887922730899738574949537579461932660926841486608700705879598144435984210464281985528874344356500932446883689564737686600737959507787856429069904288970331813759410414840511230497215619512774309429308991679430622840044283799612072651003698080121381047530968181757594326232378248137653665316332704432945349603879794172804009233808305456240800877145518188462952197336801023130434967064003270796277728640533558478837158707461921190742403556056386511761047065431768763158936338241322410321349332603356138307978174638598135291139465003475919266381537492422219217817867967757767127215920065002287909889185670260558693037513617674501026301466504335285984861837834151808652275098084128833939310671561840462421930476774779532019240554172806733952035694312071396807652442572613540165372236800915032390889192168690702650276913648884698949033536613365986143614497275864119889660670093097643121335307046830017803915216050088244801025435163397920918719976510523218303825472712700445460287052706954439185892644458259779099365271612907628821541420955512936806479909524248506510690539162881207291314649971513493399129966563157353683269031016319138241228342849958378731372744044130284488353642798823246812775535102818099830616547950367311800010748047992883068639962218271402281410758439082873896695701353211112793453924223131200132171920443041645398)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [33059159596418252840116,220045751854805405780188352,290169057761098659410779329,33650140068275166026948,92450862609888940347690410658236848912951621721398,232516745676592715958678362549919152583762443261713642863218117555571179560289,1285031179854723541911209658019409779924330,5787265943849417233198306181079425996072513411371207695724,1399409925262638335228344594871771388058994,1677032477971102515433629761863673190096245,422945496434477560237407537884322037509007689195437907812681686390,92816505546477671354031900157256269604977074118038,1904777180582647529133493145996964345668549497667943695113726464175191235371113974,2991036027539935419265994530295,29665643473728565222904,8386098440463369915213650773736764617545948670,1034940113935676811845838905800287695340074028285924783982032742603414010381115739092247322111]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 18551564683466947319622805214738465545625244528467678248965304341036981240675247765600719664721648044548751774850743571948156090764887908852404372119885599454266939949642221737337769443695119724946819411491661743590377624871344932161256942170565174284759488251899480058882650010830018999674300277301691229503609546138351724343155945617753507517614523094665211516216132401800429889274979691078281853392683387343786782345349130251533730770979887272864405162961006113445185573559418853169853537382230132293357760567216010693814407257733089258313808535529596615509703071340399093759187975468871191016946395461228999739820688404116124738956364209451255239336962257303392273254466168375096504238579672731195538738240825052034416057514740611272511758607486857601260170144459770947944870776188890281244390721278889491400170271026108586953248725881682059427619325940191156853624803872560938072586640800289805150333486282334902985098351427439078548880807753419372330087430551096957324595997106926837941482931098952613812534018452728677995136539884773396961676962713663265549607909798931661240564392943262111609408831939854313264946189079912877291604709871006690353890720646784028952913054526079027363825673781474708288958555397754530320089649344304076814582521240977600307437067321881360913605665777587950144543128395614964369558022021088485841180946890103709441177445439878897150486261150080836380888848440145884796790703497775813197937420013891513820964580620913261714210994315784677728942670255436055004249374085614264087672378018158722641234936663709030453130337049737090036961886125526639509996390294016242354895087419490549337566432234124720640647338542235019891961731962460363835975133078403519315397351550179602576876865683550833929114307408497997857723023337042361108658658078289206161524777001715268394812571984730715246453945895396108509357950919823190089759893009060579037116275043062623225466918622216466721300084043068517962748367815893518681107828680238916805677926522794414505998486765662264431429098793249450948179959477357134909155062940872917756438892470428016598566343789935555374683542141360085533441705970099719766955928744573428854881157604210851823316424241346544664579919972835923944735683533358589650198875792247797796608527803281363583730415159893509603697695867813403941528258264720278453755033509187176937990338616013805087457454058560245935725791212641547807528431589317659497101671838040046685340274998327864667734577336571987256971839862556596987530126881205161723318316016390846348898416692519922279239550947379265401174451895959549705357587952483708150967285742664145595220793981856637954262220604265635356731771507032458654280261017892963682350801951746688409117178814968640927776857232507428910914953087822780907369243300728595230546168589623274921846885098523701215877982916641749325167752779081028399370626388)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [718423790866740270229510397147362476902980268126412659,643803781651498107510304055156,51629088920224311552417912339394779895615929654707866204807107,15603934663333048086846051318837339027633356516503763416773093191718287429246223556576,2379038956050393296544658247465406103914095493085618812695425854501537566182514682,9023878545665738568045150877244414525213422760278710427643,3723878398533530315999117352956,26044416555560526430683782720692223]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 660650343972098131996095910972675957958173482816483583361173658881841211259682665838802331873378637284461081050043738286223232654989879567488022272496364924127508282378715967371362441105714844865069392888876866707323520649784820464010566886433535426768978051792153517806199118642347445767249063366181294658617066288023461083440203598936592324084568014003470287133381989173793382710547850693185611630171440606236849064005174824405927053629132875041411452249523316300606140543424453056019423894946424665845041521732855719524448484534882670042856976795126483843439630617053043604243977233167257921548879242094880567754867641935011370186665537291133163269267244272367315648053831171914085447672034295446385463940992365203319295813134829631142923751445891056801833649484644297715289770433545986367774952437159904147441319950624605944360639978787556201517521859100548433009296066566537536590642300542083794474108499016894345205992677493471592357821075493416582086232641654858526799571977446009319619883031419785724167041378880103936121891047379414968530546025593500830362306366737864301078099717947525084266871785256732593388992916308210572316289117026163674398848285574020868693754562787672778894337099249303689103648514527509074121651250701069018173200886616262612430408869801269700870444508896038867869528614817160377864887897348561261207476425909696752363696702069689746146597231514569112571453084244950591219349259260072032364073576323432348774862313484366326882021141909701257089768155648151854710705700300807290314751409951878950193881752043368748723076679895224607696989230890008485609987550086634060219306510321645428386723683476577280374840614877355036432620069557403903603994319142823670503525248281751336578582052246918072614061811377296338226388889750316665947564860396719126768519238245151380999206885244717183576539502997270134777615768773155604937360038008316479113565427905935499481830051413548933520655848194516899885049833894148128559379219020120741611880695134526905142555982654639980886323089389184178234771799703567030826459852334725408788546965551047940516047759350824150846838142299172634612715033586459328814117754805292209578021803796967440396052658108860511772219080384428436993365280357834467380163181447837055112851358764897511221890872590393767589127947519386126073554356198309991693540300498970033142209084886111583711796629607238346305873674221998064227495131994827184745295064572722834585387384628959327530585492123152484071450080705215131931685342285988271439797854477664464296403557056163002774307565748786582614053015372892034410177961990355069833134613490611590407382509181068109593863828782180108920522341581949599461489685724760616844920093012931582780920434354070524761978226799004274034755661358271833615048870909491911491864214613252640858456968)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [4040782583748739252703300100290,960869372116263080556467894140958518139693864266703050,144704362517361191149168922461801473905892040548572,213351479115639299944514897552012353762,6253312222877831956798236226792108810918584609411440517404,32210268956585868438139043085230366,66503989503131502836153518026655837946335376351529,25962682755250377395123677681918251,1682441102953482770619957652218176937107765,84415876746691316183847136778507493774,51629088956158252487878783977513764009896926440175171686801807,93912587189317010602483879574970222662390145294744,3464769506792147422797656569567270980829633709887878872574980048986522,220050178208687570913272219,28383391806224696772299602610936819306101919411080506257813426419822141894,23193337314888424474339628188599805192714480063209327545720978052316465898158083482071,513810151120622790387409370,23193337354678703068762672470232024996556684148539038337930927372281615293306183557600,365111831775401148487541218,453169370941332687849660694425122941435511039332564934465256692450844405520010359481325875175019823891371358739964406,51629088920224311284798076267608345960493185152070611691807224,10280484772699112709790817353189787759081034654327448775952301478867951225865889623082925939040765,27499482950356023637850768773523429076152251992273377393906057538978390527]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 58720723450720733914842580271064522368578861484005683459448674095904828448655724100343461024919059206898643002845542348095796261470145388902522329653426460656499095526676843284980826380743831457459416680823039049811516485070101506206990113324850025514928375803765796667686474751049902212951555115299987074081503582067321790764693063388576306960867052745136431264916620408483025759682526088378091856901297160590041398335032089196191781259604367118431122471583405155733511324930192516306805831720365811270017499807149378402024167894940732213510680985639978130127380361767727362840739627493518460951101183772680296378851906003572065448609611612764644694123579011118581086376314017950588426149897250291340181387495377004345417368735546660390432376083969543033345116733506509054828085612814155282137242865465908145566126212076103374075456189547433670127677916893996290415373320642004018982526986697670269397714713648285500289743140029844662521219645605436658334038697764955797405191898711595666826056581074780063138771802214454223338066095108723849148342779239749996680116414676163712208691725515504168815774729359326268953923430212486267506865874641779174281800394761067480646207419787914194668906774860757191738903852750212841242575160123542957220524311258710712210913567176175728131291126816581756008338907719116865830710360227085292840084828086094311176239408259378138979754597180449781561655771454178528641318862178037847250211322770346832347501641926294434967783971942959848637469240685066352089838406644768131117232637170977786116697759562419711457731958793043767552701114872803558897635766989012794141281019282469869173866925268005170677249399400740383811569016382592181947182294698364327652464415120885937418346469483182775960543370972505598746840592540680219991387455173044538888804864751713089165132214089527312745268290855529530920496921408873401595795611929958441462185004335130924829105040374775015957513670844039402055404489247516835158206838044572653265835432758458330741070136263156764299679018012366344339760679427630504853372691413068053040636757195355156324641153114267232559200504893782626854379200113545465715861846816891150901932270091671566635669438975247012023294403583121846363912154871718959487396239729246093760818692127685290319612029615490676120190695618706892579566177184024706085757601810719688299494681396693253872520154470292140279224912717675923920322776952583707212291654321556123226829301294622458976826862207177436088744750213336746740034637350242175637644587012507902606313413092434865666304945196162184734579046512493488014800327588555256227442227626033514752360836234351436258949866584229450307855122860308561328712667997498927628744775723662149865745352102537553428145416548776828400521619613753678895677270964406524666358914598329872154484161692371077460805659399958923308590869360554162606218787755935254545530997831582412316401311909019708320429)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [220046931581717402550444606,6302379018582069248632577669385710673644985483520843358786,8118026652245585528981794562685254196801970756,299840462894860618373440084,20203617472902108736125902931042915,10304672454430092307594128318243458,30992789678531565876379096182628995,3783299521305122723869572932233,162183666145628870042725544627421127311,310729505017173730605605521,93181479624089184177235766548111685190268663571090,6302379007255431559318080053307153220093792081187366150803,6302379020408946295296206317140316714540339258090759037588,6302379016024441383303497562529262216391490199122961408661,6302379018216693839299851939834789465465914728606860223126,1257880076069948437562737533592,3169280050826692272139925955226,51629088788521821898312212557069646843057181520380807210771100,10385802025136883935279261779665567,1355827191975905247057176412669874427077280,10385851542738455350496850518909602,26043881727983312981501561618965155,8118162781143982279803896095824234680905802404,1125538956567629840862081729957992614000231797861065384,2831217938803552619050251644305950919178377679826504745069449976413535508516512425,153551436710386915750322892,2466261898843615305824466576078,1257893374253964196285978583760,10385792168765562006875540051239636,90988825629425435076824971774636594392142800691937,2466237717670549623838492697315,15603934671475121720166217570035933274062003711694339616383681078275140540347106370289,29856974740725743986942751649833716,75530551090355645234157510977093386921307404960805834832618253,3109852884902137712962876285787,696982702600533162113296851814684260574046,51629088788521821898301323521329038425747988963108031539618670,422945697718571877534372053004975780021399398290406247490950964163,36749859820935689577414,15603949496481929702222496627904623346584184817635080425988327827533825859627021935615]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 3416796436662430767962774097783376926071792040083107155705732471736989295608099867320101420354743143805848804184318286926504119731294160771204077095871643550724091644033112105112250742972403118536651323436040431240436341233792874713775968587065060002922345787417066095731872729930118429205702036156982319252942362833245708121412558601674283357741244049112728773136639457385886893893093793795700968297505594975105352541117072196660577581767293308332347409393859887503523345293484520831564772208864854700235958909974050921652109004605629247650707913415645002878547190712188558595382017291103264497639775693808796811632067115178718766476207785303645398821279958587300747618697982981349577279534136304542756997307681215735187198577147525082995946351812597282382126507629547586042018080509822329959155601519439240106735824816585683233243365033389709916110631823797971368129960155165729022768565739558275794821148336624936835843087687514195631080040925595250990327269716507997167563841129442943984220558088392924559711992566455335104443438697505611484670526983024236252672590539315562053269191416060061938669238757980893221370879679037724794953766182131108109030468532694212291125522716703622447702855813154844643492391804090261061815877833684046757677741868219911244338588004485642208153912486394826621053647574556359344778606121809031404863973815607435003896393167221682597050362163807000492913727211975467763882523608047276081769807557666256222799231555562160613439840218086586623549689890041004867359541989855432405572411952249581775670761557528373741194533114360027955902170930220953400506861257875238123162326993296384808570845485352558503199532934548996020496989597971913594824154101906577431565969371187769564918023132097672337346446018476237806273598198921911575194291131057242443753098027608033307971082691473143820590150693588199042032460118446867422613041023222045543606730182134268199751190982827439423634786321082506067656191339960562489307782417938249295386783196573866139115830715543511596104391100267228957090252667956035770503462961598807521630261088666598628852752973973390966947229930260260555524599002959674976292113233902148258529201755115977780400196699323147237055933881676606172615343734653617177417631058462494204462367442350727979897261062602499781172516071726529867236907676175434460741347051809699204084833440016865357529616016049142490551803386700301570223362936288030685152807812489026942076191205104885638913954564311201335133050659667757183639362716936838218912341259361270328437713332331815818905580983515751366236402782542868395687819633067194579460165956739207594771134553160352349208436459156916129919243594121616776929202120250198685758911909522797420399921191003290078377823274709561575227036978301820784031900780051836934916388795123360895805044812549745529543850363845230320573540941675049963956265715789779154259260431113086425486952165002057880496362635281533506539503525917466951001726200569411395711089733149998868260795542956548814119660247627218864383226095434653888697700954385346716017568963911640)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [6302379002505105212194985781412130958523724796501829788750,3723878398533872721526152504400,14766604454508719723234773482742866,33797804220431612355670,2416739461273719729719708132530,29856974723800339592255804840256697,3783299521305122776650426033342,28383391781533289223365163647817278796387841490654916188686951785492391105,6302379002505105212185680941151493701143530626631888446659,10304662521888474695974738365686998,422945495355570764990706036325139318928233654446281514267509171664,301058836564314606005331409,51629088788521821898225098277052504003792928220091314108016082,379619974628471217819821523,29856974723799454148540266781779413,7871441898934947078282849026930468157096268791046247491035,28558900509164714061609924083754465,742390227696879622167754829201333503652686578336966116,742390227696879622163211203008983568628629361335739887,544798489757093820399136150078161280981361623585465855]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1335128548586399994399706308081984762855838951165700991706800957748144619809920907018720840966437913758274199754327537067214256883042093973481828292821122532045150401317813745997063523567840459107832588242965957415321154416986229359622861835411090610931159777886761395311492916716153220883590813637417812549214471725219915451400859947714768797495127276042615132900993843157113072777154927246440431237502478567549640085452927980222832657143292468993001726294527525881051635942059797402252440551488081012707532381807949674184874173065962104190389109062482577520116256070339602725673520442884163189285731847159150819008768663824918226150539922121136811145785419269942519674437664294620591780052711133048416762115561421289660144709864975203793964627627845391072595353914687346153897189997266621178151859038602474983318305093559638628361464949234961083624096687203250776263625095819308200939624228433487987621408120072541864977919027191658837307896468542910101250866224316308557291175406724199406568333006911110160664418289810181217766795494352039526004710577682878368851430904096800184337316738121354892487745368253700378196983605539633243213745087075641940542878161358728522861448303955513191346231940102124505281541240551386503476229067819900684414997038394211799239944620817228972672631989720492181946167774301255540664590642772417881019027139516273939222425360649370271149481348680204225997607089770363645519198490022273956637085086018820977327122258946762737398065499434003635061552536921940371341593788916251654044062891486810591131504019897837900797376540249545375987417396359552849250448980556520897964966180704302553593229683290613430257321231809431892281602285162533419349064045248947102008287987608309383233594358432904790519573587902587314584717432150173969581612763770262203431882602584673600072066869199804565803541515327992158479245089830637493931673661986856229750937960072945292422506811455824902486587934406859627087290983435350423551403157267455797810567715697567378101265576574228764471671172228040551412290665618553854221825178685905217580660881009566914484006062678359793245066284459484175902054233567737339601264669756538874124460088498834115749114685370875234290399033885723314599634016290935624434887340988283978047221580032665359211692606637517950186376844153064386937140923674865890066251405779494642810281756797927985838864051753401856084170566680934683594481515446852470755702807727481815532238344427407720978926945327639792590016517938316569804357310633230083345387846750520624522114151140398892890700588921277558383442823690928224771870449884363770186980324398061622684247636056558459903258261712892391915926358327330877091597689285367167942092907771580800663106564069618983426199863951863804283989353736750083996866266415875608733206815433719945472283856118705676165960121947630862487932496760808082864305579153783231772391538171519955770164088)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [51629088788521821898279545449846108267606647271274597567080042,6302379002505105212185680941151493700700790734673140426347,232141652194122239212693100,478761484936488648791762572,14766644073426270429672445659195021,990986667620115008673202846354879466612370,4314014412239457937911712673928199939931034337391088837539912576050846,3050356800613450082207563687591,6302379002505105212185680942023010742650503933115272963753,270826244899466171747706539,270826244899602522196092588,3783299521305050683868794791597,24339891873029890508270741239015087,6302379002505105212185680942023010742650503933115272963764,77100497796108037216498384104569218741,301057655846588686485726907,25962603507745050016952017342146242,14318069391495640289815795562383205054618052304,18600585601120942587113599606697196462533650137,33945864616760112260828,960869372428538847550264377993671135090943033590327029,1143451848977090127184075558049867242037152568412153591,23041778044314926414897535674623738,3169280050826692269940902635262,29856974723799011426673701659518719,18599812464296283678885339409465727445889885957,301056475002731207444866824,165507466272091267261161478448526075662,2773112635984218767575747274512,301056475002663029939316497,17526121473371511968435389931464467,19148892559436278196878197231658774,305894982708748275343435543,301058541308287835116971802,6302379002505105212183683529453726084197440409366493570844,310731276336950367192033054,310731276336950367192033056,6302385011104157714667266898229508214090893086712180680485,29856974740725743968921741038102310,148888302379985734306245737743995873063,549939509884731430982042440486895825725224,117293624395216668730197732378910455716580690929464,287144239879220356423263423633149568830,3931917597239485917518923114377,6302379022966574160625285043891684520587683380237333079952,6302379002505105212183679716301293431020868289967181178864,422945496728716701891316409008979957942260553627851874315396884479]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 399607323821414141649980726038659846259839062525026259474146327428537087592811457793400803117454688116720998287339890499918605285176510842028604666087587609048090140585786629606529047438571488107051279620200698651887111700894225538146552087296816229936954045351334558690889163244886369151819359923648137972274065028037068134147262371204947978281982369401843280008135458569411810709829908558632279845062531816328946976094038186977931719848701571681075856730728925066011261380849462423801972320388919821786587197013046123373008841607385133493631356287087056605910266308527217678587766691208957471437783636715387019387962323506774794317652014088841632480779248128126911165762025030853625427479671897924446317881583960464869177781128117525754072141928903840918061955575193793584747167600844441424430579576259582211215791298813414793677604218779733732720477055880647509257534890243373705597353575276049567776324328804000580954442964212054034853790123695309100378426367381878005013990682472242850338805218814644335306108202572185842081550046046487417122426862977955280152334779900783130332445598442098541834793268308987676806646744187741320826344109580831148233434524954234750740960430325503202372689615746218006796808045932750208461421720048046058147369874890460022232472337948038141571307007878705611154321322161624015941889388397903994577931741937683410685020884479194737962760413160580858518566237306909780616837725280637057638990572721327037333533018048298111747706423083877554463831774353929910223887081345574090240998206377547548072612874266725812133500205687209558942241660265696408832686160646576123458894188222153834945244591724844135741187496804322429148547855376252922058002802196948750356536817921306709497064392593785586055595299151725136685463683684608010331893745171862947515940219491603083863408320088844302333104486343736820832188592548324579688088391610358839419270521292402632517244511314803863405137133596366356625694705016346680654721546974509657248357223797290036842910348914081012047480493428302261882506554050297897750779914856963219041228913343714156842560047489652081233801351271820384798285525969836587354122626149450052108120728970238098905522580754490366390551927344241341263244265843900168572685549838132805758339952984728394029161107374383828219406382986176972231142164226948376436664033604464326647277402723634362084130026133147247802160837044529824022200594757529825301100439014932335798335079748907681755640291819008776863893512928365760617028051376863665601470681013685880419309492931031375939767284192176713291282890595559400212756940888281599006787534299985900397510855803507612495040176015015116411808048946202631433860115136725378754916950875752487771772157585963749949615759279697134290658297703906540347303316727284397801565518657029833062876135764904205571196193276608242587913647084043940243459572752900207518698222040320682863413102865501204012393412879652541754548894210328638752585799061707254980855281497265043221445827084394232757304371791849302744964171177423054134613751649417034708586781475254730773943709542959265687504154245081980397044866768386672719452361868362768998208138223271602927105203336431260440192318139419744110692623825518593533)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [93912765421049374523515697066505155429553929103645]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 286 s12 10240 (Replay.Compact.unpack 286 10240 8514099128876046260569374334544431163289052851836783330580507247757334335855420819496348439684906917108303475133014687374701515094587547149690397587624430692736907016797103282927425898020139538027513114770753875368217340980401297794050118604904862214586143700692781394155657443621646278850854296164660149908572718679876260413543584182808990352745525343157583982116282073411557918629556721686083620988478632954635739399657911985261871449875735862776218509501104017761346061636332886097150420464384981550199538197700305124264337579852495088453501739130299409899721902174133941181725205625516894904427874162160302065117000129509936628833685007518647056105242493105075714032964905110416313728591606473825120774024226694469308720757369811025202636288190064899184792522783143892116745235944473588171142249829525601983093409716448714646486724192512778689651595400478335930315181439727819943818907461537777128758930241372740430827450110947356734382422298360052040332968827894812148199290621071265988708825127698162228973612866800506108352544877583551596757982566723613512995331562756410226627724419039079709611291090821825343190324633482426756767410000876423534823937374550111892183273942998139561238549188682573785115985281045837213602666307449344255612190661180148087389289198818011485097011245318424198599943897612426741942863626575953031600417037293634457898787352635299520300307654168181435751718531746996539071630882866967774847777607467925283399374286721599664004509597524783026881000729102516825643349358729224308509606884783703806006139851002135165534342525)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 246058189629296915281373107356644158248659480005217346847950079817216384040960 := by
  have h := step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))) 10525
  rw [show get s13 10525 = 246058189629296915281373107356644158248659480005217346847950079817216384040960 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have bit11 : assign z 126 = true := by
    have eq : assign z 126 = true ↔ Seen z 61 1 := cell (x:=61) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (246058189629296915281373107356644158248659480005217346847950079817216384040960 : Nat).testBit i → i=29 ∨ i=40 ∨ i=53 ∨ i=54 ∨ i=59 ∨ i=65 ∨ i=156 ∨ i=180 ∨ i=182 ∨ i=192 ∨ i=253 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (246058189629296915281373107356644158248659480005217346847950079817216384040960 : Nat) < 2^k := lt_of_lt_of_le (show (246058189629296915281373107356644158248659480005217346847950079817216384040960 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (246058189629296915281373107356644158248659480005217346847950079817216384040960 : Nat).testBit i.val → i.val=29 ∨ i.val=40 ∨ i.val=53 ∨ i.val=54 ∨ i.val=59 ∨ i.val=65 ∨ i.val=156 ∨ i.val=180 ∨ i.val=182 ∨ i.val=192 ∨ i.val=253 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
