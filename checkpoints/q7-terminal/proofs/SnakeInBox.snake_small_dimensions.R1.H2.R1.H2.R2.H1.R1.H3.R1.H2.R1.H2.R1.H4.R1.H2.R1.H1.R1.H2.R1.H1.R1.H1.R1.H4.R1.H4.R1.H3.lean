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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675))))) (.fork (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 10939850883) (.fork (leaf 9866141827) (leaf 10939883651)))) (.fork (.fork (leaf 10939949187) (leaf 58638879653990817760051331)) (.fork (leaf 20341837570051) (.fork (leaf 20342374440963) (leaf 77524764762243)))))) (.fork (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (leaf 81923079708803))) (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))))) (.fork (.fork (.fork (leaf 7231862348606289805445) (leaf 1105927)) (.fork (leaf 39033266823171) (.fork (leaf 39033669476355) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (leaf 109410601984131)) (.fork (leaf 109411004637315) (.fork (leaf 109411541508227) (leaf 109412615250051)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 79791760605864921497911300)) (.fork (leaf 84122371432581) (leaf 92919001325701))) (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 7379382255801213173892))))) (.fork (.fork (.fork (leaf 41232558546947) (leaf 41232692764675)) (.fork (leaf 41233498071043) (.fork (leaf 41234571812867) (leaf 111609893707907)))) (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (.fork (leaf 1155085) (leaf 24740957921293)))))) (.fork (.fork (.fork (.fork (leaf 24740957888517) (leaf 42334217674757)) (.fork (leaf 42334217805837) (leaf 95117487743109))) (.fork (.fork (leaf 112709673787525) (leaf 112711552868493)) (.fork (leaf 7526974222789667537028) (.fork (leaf 7527046286980976582794) (leaf 7527046286980775231620))))) (.fork (.fork (.fork (leaf 1171471) (leaf 81605370651179753903570950)) (.fork (leaf 81605370723245044522893318) (.fork (leaf 96217938927759) (leaf 7600842263877932630150)))) (.fork (.fork (leaf 7600842271574514024582) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 114910844559503) (leaf 114908697043081)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114910844559497) (leaf 6493974569610265067656)) (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016))) (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (.fork (leaf 1204243) (leaf 12645793161219))))) (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 83023128322179) (.fork (leaf 85222151577731) (leaf 98416291111043)))) (.fork (.fork (leaf 116008477155459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 7748434236364146507923) (leaf 1220629)))))) (.fork (.fork (.fork (.fork (leaf 15944596496403) (leaf 29138736029715)) (.fork (leaf 29139004465171) (leaf 46732801122323))) (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46732801155093))))) (.fork (.fork (.fork (leaf 29139004465157) (leaf 46732801187861)) (.fork (leaf 117108257235091) (.fork (leaf 117108257235077) (leaf 7822230220957683957892)))) (.fork (.fork (leaf 1237015) (leaf 30238247673875)) (.fork (leaf 30238650343447) (.fork (leaf 47832447000599) (leaf 30238650327059)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 47832447049751) (leaf 84023517438318590189256710)) (.fork (leaf 87421443301523) (leaf 118207768879251))) (.fork (.fork (leaf 118208171548823) (leaf 118208171532435)) (.fork (leaf 7896026202252887867526) (.fork (leaf 7896026205551422750854) (leaf 1253401))))) (.fork (.fork (.fork (leaf 18143619768341) (leaf 13745439023113)) (.fork (leaf 48929945346069) (.fork (leaf 48930482233367) (leaf 48930482233365)))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 101715094462613)))))) (.fork (.fork (.fork (.fork (leaf 101715094462601) (leaf 119307280507017)) (.fork (leaf 88520954912905) (leaf 119309428007061))) (.fork (.fork (leaf 119307817394313) (leaf 6789122479188201341064)) (.fork (leaf 7969714099905612644488) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392))))) (.fork (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (.fork (leaf 17044376608787) (leaf 32437673631771)))) (.fork (.fork (leaf 50029859676187) (leaf 32437539397651)) (.fork (leaf 50031738724379) (.fork (leaf 32437673615379) (leaf 50031738740763)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102815008776339) (leaf 120407194820755)) (.fork (leaf 120409073901723) (leaf 6862900449933387776138))) (.fork (.fork (leaf 8043618171440365453450) (leaf 8043618172539877081226)) (.fork (leaf 18143888236565) (.fork (leaf 51129505521691) (leaf 51129237069845))))) (.fork (.fork (.fork (leaf 18143888187405) (leaf 51129505521685)) (.fork (leaf 51129505521677) (.fork (leaf 51129237020685) (leaf 85835946946058649289785356)))) (.fork (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 1302559) (leaf 52229017165851)))))) (.fork (.fork (.fork (.fork (leaf 52229017165847) (leaf 52228882915351)) (.fork (leaf 52228882882575) (leaf 86441664369572614550798350))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 122606352326811)) (.fork (leaf 105014166282391) (.fork (leaf 122608365609119) (leaf 87421577519247))))) (.fork (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 122606218043535)))) (.fork (.fork (leaf 122608365592727) (leaf 122608365592719)) (.fork (leaf 7010483411371519295630) (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 8191210140077751713934) (leaf 1318945))) (.fork (.fork (leaf 35736342749213) (leaf 53328528793629)) (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 53330676293663))))) (.fork (.fork (.fork (leaf 35736342732825) (leaf 53328528777241)) (.fork (leaf 35736342732817) (.fork (leaf 53328528777233) (leaf 53330676293661)))) (.fork (.fork (leaf 35736342700049) (leaf 53328528744465)) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 88521357598865)))))) (.fork (.fork (.fork (.fork (leaf 123705863954585) (leaf 123705863954577)) (.fork (leaf 123705863905425) (leaf 8265006124671624773784))) (.fork (.fork (leaf 8265006124671624773776) (leaf 1335331)) (.fork (leaf 21442960056323) (.fork (leaf 23641983311875) (leaf 23642117529603))))) (.fork (.fork (.fork (leaf 91820295217283) (leaf 94019318472835)) (.fork (leaf 124805644050563) (.fork (leaf 94019452690563) (leaf 98417499201667)))) (.fork (.fork (leaf 98417767637123) (leaf 124806046703747)) (.fork (leaf 8338730055520019054755) (.fork (leaf 1351717) (leaf 29140078338083)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 55528357404707) (leaf 55528894275619)) (.fork (leaf 29140078338053) (leaf 55528894341157))) (.fork (.fork (leaf 55528894275589) (leaf 88255274378863047984037892)) (.fork (leaf 95119098552483) (.fork (leaf 125905424130211) (leaf 125905692565667))))) (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 125905424130181) (.fork (leaf 8412526037914533249156) (leaf 8412526040113556504708)))) (.fork (.fork (leaf 1368103) (leaf 30239724199971)) (.fork (leaf 56628540203047) (.fork (leaf 88859811084653856798556166) (leaf 96218610196643)))))) (.fork (.fork (.fork (.fork (leaf 127004935774371) (leaf 127005338443943)) (.fork (leaf 127005338427555) (leaf 8486322021408760414342))) (.fork (.fork (leaf 8486322024707295297670) (leaf 97318121824421)) (.fork (leaf 101716168335525) (.fork (leaf 92919941079177) (leaf 97318121824393))))) (.fork (.fork (.fork (leaf 128105521160359) (leaf 101716705222821)) (.fork (leaf 97318121808009) (.fork (leaf 128104984289445) (leaf 101716168319113)))) (.fork (.fork (leaf 128105521160357) (leaf 128104447385737)) (.fork (leaf 128105521225897) (.fork (leaf 128104984289417) (leaf 128105521160329)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)) (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208))) (.fork (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)) (.fork (leaf 1400875) (.fork (leaf 32438747504683) (leaf 32438613270563))))) (.fork (.fork (.fork (leaf 58826892337187) (leaf 58827831877675)) (.fork (leaf 32438747488291) (.fork (leaf 58827831894059) (leaf 90068884478223274941366282)))) (.fork (.fork (leaf 96218878664867) (leaf 102816082665643)) (.fork (leaf 129204361732267) (.fork (leaf 129205167038635) (leaf 102816082649251)))))) (.fork (.fork (.fork (.fork (leaf 129204361715875) (leaf 129205167055019)) (.fork (leaf 129205167022243) (.fork (leaf 6862972516324592599178) (leaf 8633859947400709554314)))) (.fork (.fork (leaf 8633913991695816810634) (leaf 8633913990596238000266)) (.fork (leaf 8633913991695749628042) (.fork (leaf 1417261) (leaf 26941055131685))))) (.fork (.fork (.fork (leaf 59926672416811) (leaf 24741897609229)) (.fork (leaf 59926403964965) (.fork (leaf 59926672416805) (leaf 59926672416781)))) (.fork (.fork (leaf 59926403915789) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 95119232770189)) (.fork (leaf 130303739076749) (leaf 6936768500368374268044))) (.fork (.fork (leaf 8707709976289488486564) (leaf 8707655931444491223180)) (.fork (leaf 8707709976289488486540) (.fork (leaf 1433647) (leaf 26941189349415))))) (.fork (.fork (.fork (leaf 61026184060971) (leaf 61026184060967)) (.fork (leaf 34637770743847) (.fork (leaf 61026049810471) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957943850287122169870) (leaf 97318524510375)) (.fork (leaf 105015240155307) (.fork (leaf 97318524510351) (leaf 131403519221931)))))) (.fork (.fork (.fork (.fork (leaf 105015240155303) (leaf 97318524477583)) (.fork (leaf 131403519221927) (leaf 131404458762415))) (.fork (.fork (leaf 131403519221903) (leaf 96218744414351)) (.fork (leaf 131404458746027) (.fork (leaf 131403384971407) (leaf 131403384938639))))) (.fork (.fork (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)) (.fork (leaf 8781442908838841073806) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)))) (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 35737416622125) (.fork (leaf 26941189365777) (leaf 35737416622097)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62126769446959) (leaf 35737416605713)) (.fork (leaf 62126769446957) (leaf 62125695672337))) (.fork (.fork (leaf 62126769446929) (leaf 97318524526761)) (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 97318524493969))))) (.fork (.fork (.fork (leaf 132503030849705) (leaf 132503030849681)) (.fork (leaf 97318390276241) (.fork (leaf 132503030833321) (leaf 132503030800529)))) (.fork (.fork (leaf 8855301943827497320592) (leaf 1466419)) (.fork (leaf 63225610018867) (.fork (leaf 63225878454323) (leaf 63225475784739)))))) (.fork (.fork (.fork (.fork (leaf 63225475784723) (leaf 63225878470707)) (.fork (leaf 63225610002467) (leaf 63225610002451))) (.fork (.fork (leaf 63225878437923) (leaf 133603213598883)) (.fork (leaf 133603213598867) (.fork (leaf 6863008549520194945170) (leaf 93089501971846011145191444))))) (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568025196665124454420) (.fork (leaf 93091568025198314593222676) (leaf 93694038668630720082395158)))) (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 31339772813337) (leaf 66524279136309))) (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 66524279136281) (.fork (leaf 35737953542169) (leaf 66524816023605))))) (.fork (.fork (.fork (leaf 66524279119897) (leaf 66524816023577)) (.fork (leaf 136901614182553) (.fork (leaf 9150449853405433594024) (leaf 9150449853405433594008)))) (.fork (.fork (leaf 1531963) (leaf 94902964506261946789871642)) (.fork (leaf 94905178124558541550665770) (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)))))) (.fork (.fork (.fork (.fork (leaf 94905178115550791936065562) (leaf 94905178124557991190806554)) (.fork (leaf 105015911211163) (leaf 138001260044443))) (.fork (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)) (.fork (leaf 9224227824150620029082) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890))))) (.fork (.fork (.fork (leaf 9224227823600260169882) (leaf 35738222026805)) (.fork (leaf 35738222026797) (.fork (leaf 35738222026781) (leaf 68723839311931)))) (.fork (.fork (leaf 33539064504365) (leaf 33539064504349)) (.fork (leaf 68723570860085) (.fork (leaf 33539064438813) (leaf 68723570860077)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68723570860061) (leaf 35738221977645)) (.fork (leaf 35738221977629) (leaf 68723839311925))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 33538661785629) (leaf 68723570810925))))) (.fork (.fork (.fork (leaf 68723570810909) (leaf 68723570745373)) (.fork (leaf 9298023808194401697948) (.fork (leaf 9298023808193998979228) (leaf 1564735)))) (.fork (.fork (leaf 35738356244535) (leaf 35738356244527)) (.fork (leaf 35738356244511) (.fork (leaf 69823350956091) (leaf 35738356211759)))))) (.fork (.fork (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 34638576148527)))) (.fork (.fork (leaf 69823216705591) (leaf 69823216705583)) (.fork (leaf 69823216705567) (.fork (leaf 34638307647519) (leaf 69823216672815))))) (.fork (.fork (.fork (leaf 69823216672799) (leaf 105015911243935)) (.fork (leaf 140200551866527) (.fork (leaf 140200551768223) (leaf 9371810785588751548590)))) (.fork (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)) (.fork (leaf 96718788228421268288241696) (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 96718788228420168508112928) (leaf 1613893)) (.fork (leaf 97926681079912863791333380) (leaf 125907840344261))) (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125908377247941))))) (.fork (.fork (.fork (leaf 125907840311429) (leaf 125908377182341)) (.fork (leaf 7822338331541218279556) (.fork (leaf 8412634141899923931268) (leaf 70)))) (.fork (.fork (leaf 198) (leaf 5302198343)) (.fork (leaf 4899528711) (.fork (leaf 5839118407) (leaf 6912860231)))))) (.fork (.fork (.fork (.fork (leaf 6912925767) (leaf 5839052807)) (.fork (leaf 6912794631) (leaf 807167736395659413314345648134))) (.fork (.fork (leaf 13893181639) (leaf 14430052551)) (.fork (leaf 15503794375) (.fork (leaf 13490512007) (leaf 14430101703))))) (.fork (.fork (.fork (leaf 15503843527) (leaf 15503909063)) (.fork (leaf 14430036103) (.fork (leaf 15503777927) (leaf 69521130762156212991049862)))) (.fork (.fork (leaf 1646665) (leaf 48933166964805)) (.fork (leaf 57730333745223) (.fork (leaf 48933166964745) (leaf 57729259986953)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114912455614661) (leaf 128106595147973)) (.fork (leaf 110514274869385) (leaf 128107132035271))) (.fork (.fork (leaf 114912455614601) (leaf 128107668906183)) (.fork (leaf 8560262142083443753096) (.fork (leaf 74) (leaf 202))))) (.fork (.fork (.fork (leaf 817072465783336024931681452042) (leaf 13893214411)) (.fork (leaf 14698520779) (.fork (leaf 15772262603) (leaf 13758980235)))) (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (.fork (leaf 70730204155725631133859978) (leaf 1679437)))))) (.fork (.fork (.fork (.fork (leaf 59928820162635) (leaf 51132458688581)) (.fork (leaf 42336231399437) (leaf 59929625469003))) (.fork (.fork (leaf 51132458688525) (leaf 59928551710733)) (.fork (leaf 114912724082885) (.fork (leaf 130306155323595) (leaf 114912724082829))))) (.fork (.fork (.fork (leaf 121509793849541) (leaf 130305886871749)) (.fork (leaf 112713566560397) (.fork (leaf 130306960629963) (leaf 121509793849485)))) (.fork (.fork (leaf 130305886871693) (leaf 8707854109071898083468)) (.fork (leaf 1695823) (.fork (leaf 44535523139655) (leaf 52232104534087)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 114912858300615) (leaf 122609439695047))) (.fork (.fork (leaf 131405532717255) (leaf 113813078204559)) (.fork (leaf 1712209) (.fork (leaf 53331750395977) (leaf 62128917192781))))) (.fork (.fork (.fork (leaf 62128917192777) (leaf 62128917192721)) (.fork (leaf 123709085556937) (.fork (leaf 123709085556881) (leaf 123709085524113)))) (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 8855446076609906966728) (.fork (leaf 8855446076609906933904) (leaf 102157552558725185994768402)))))) (.fork (.fork (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (leaf 133605361377491))) (.fork (.fork (leaf 133605092909203) (leaf 133605361344659)) (.fork (leaf 8043744303020015894674) (.fork (leaf 1744981) (leaf 51133264076821))))) (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974726246480931749908)) (.fork (leaf 9003002018649834406084) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)))) (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002018649834291348)) (.fork (leaf 52232775721031) (.fork (leaf 48934106488855) (leaf 52232641372183)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 119311441748167) (leaf 135804250415303)) (.fork (leaf 119311441649815) (leaf 9076798002144061571222))) (.fork (.fork (leaf 1777753) (leaf 66526426882133)) (.fork (leaf 66526963769431) (.fork (leaf 53332287348761) (leaf 66526426882073))))) (.fork (.fork (.fork (leaf 66526963769429) (leaf 66526426865689)) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369)))) (.fork (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)) (.fork (leaf 123709622509781) (.fork (leaf 136903762043093) (leaf 119311441764505)))))) (.fork (.fork (.fork (.fork (leaf 123709622509721) (leaf 136903762043033)) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337)))) (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (.fork (leaf 123709622395033) (leaf 136904298930329))))) (.fork (.fork (.fork (leaf 136903761928345) (leaf 52233044189259)) (.fork (leaf 51133398278219) (.fork (leaf 51133398212635) (leaf 52232909840411)))) (.fork (.fork (leaf 121510733439179) (leaf 121510733373595)) (.fork (leaf 122610245001371) (.fork (leaf 120410684874907) (leaf 138003407790235)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 68725987057755) (leaf 53332555816989))) (.fork (.fork (leaf 68725718605853) (leaf 68725987057749)) (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301))))) (.fork (.fork (.fork (leaf 68725987057693) (leaf 68725718556701)) (.fork (leaf 68725718491165) (.fork (leaf 123709890978005) (leaf 9298167940976811344028)))) (.fork (.fork (leaf 9298167940976811278492) (leaf 9298154428528259072156)) (.fork (leaf 9298167940976408625308) (.fork (leaf 1826911) (leaf 69825498701915)))))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 69825498701855)) (.fork (leaf 69825364451359) (leaf 69825364418591))) (.fork (.fork (leaf 105784551419033653416149022) (leaf 105785658223678075989245982)) (.fork (leaf 123710025195679) (.fork (leaf 140202833862871) (leaf 123710025162911))))) (.fork (.fork (.fork (leaf 140202833862815) (leaf 140202699612375)) (.fork (leaf 122610245099679) (.fork (leaf 140202699612319) (leaf 140202699579551)))) (.fork (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766)) (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 53332690051105)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53332690018337) (leaf 53332555800657)) (.fork (leaf 53332555800609) (leaf 106390194929471084095537184))) (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (.fork (leaf 123710025212113) (leaf 123710025179345))))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 141302345490641)) (.fork (leaf 141302345490593) (.fork (leaf 141302345375905) (leaf 8302034753247350751392)))) (.fork (.fork (leaf 1859683) (leaf 133606166798563)) (.fork (leaf 133606435234019) (.fork (leaf 133606032564387) (leaf 133606435250403)))))) (.fork (.fork (.fork (.fork (leaf 133606166782115) (leaf 133606435217571)) (.fork (leaf 8634112179769926238370) (leaf 1876069))) (.fork (.fork (leaf 59930430971941) (leaf 107598678076773038304280612)) (.fork (leaf 107598678076771388835266596) (.fork (leaf 130307497435301) (leaf 9003074085041039229124))))) (.fork (.fork (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)) (.fork (leaf 9003056068993060733092) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)))) (.fork (.fork (leaf 1892455) (leaf 61029942616135)) (.fork (leaf 57731273252903) (.fork (leaf 56631493189671) (leaf 61029808136231)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131407277777095) (leaf 128108608413863)) (.fork (leaf 131407143526599) (leaf 127008828350631))) (.fork (.fork (leaf 135805726941383) (leaf 131407143297191)) (.fork (leaf 135805189808295) (.fork (leaf 9076870068535266394278) (leaf 1908841))))) (.fork (.fork (.fork (leaf 62129454243941) (leaf 66527500755045)) (.fork (leaf 66528037642343) (.fork (leaf 66528037642341) (leaf 62129454227529)))) (.fork (.fork (leaf 66527500738633) (leaf 66528037642313)) (.fork (leaf 108807456308923179341512744) (.fork (leaf 132506789404901) (leaf 136904835916005)))))) (.fork (.fork (.fork (.fork (leaf 128108608659625) (leaf 132506789404841)) (.fork (leaf 136904835915945) (leaf 136905372803301))) (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (.fork (leaf 9150666052579048063176) (leaf 1925227)))) (.fork (.fork (leaf 61030211084363) (leaf 59930565173323)) (.fork (leaf 59930564976683) (.fork (leaf 61030076604459) (leaf 109412288176133265261609002)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131407546245323) (leaf 138004616011979)) (.fork (leaf 130307900137643) (leaf 131407411962059))) (.fork (.fork (leaf 131407411765419) (leaf 129207851638955)) (.fork (leaf 9224444023324234498218) (.fork (leaf 1941613) (leaf 68727060930667))))) (.fork (.fork (.fork (leaf 62129722712109) (leaf 68726792478821)) (.fork (leaf 59930565189677) (.fork (leaf 68726792478765) (leaf 68727060930661)))) (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 68726792429645)))))) (.fork (.fork (.fork (.fork (leaf 68726792429613) (leaf 59930162339885)) (.fork (leaf 68726792233005) (leaf 110016382146554406048989228))) (.fork (.fork (leaf 132507057873125) (leaf 132507057873069)) (.fork (leaf 130307900350637) (.fork (leaf 132507057823949) (leaf 132507057823917))))) (.fork (.fork (.fork (leaf 132507057627309) (leaf 130307497500845)) (.fork (leaf 9298240007368016167116) (.fork (leaf 9298240007368016167084) (leaf 9298240007368015970476)))) (.fork (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292)) (.fork (leaf 1957999) (.fork (leaf 62129856929895) (leaf 69826572574827)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129856929839) (leaf 69826572574823)) (.fork (leaf 69826572574767) (leaf 69826438324271))) (.fork (.fork (leaf 69826438291503) (leaf 110621361578709332567834702)) (.fork (leaf 110620845065368920025317422) (.fork (leaf 110621361574202983892762670) (leaf 132507192090799))))) (.fork (.fork (.fork (leaf 132507192058031) (leaf 140203907735727)) (.fork (leaf 140203773485287) (.fork (leaf 131407411994799) (leaf 140203773485231)))) (.fork (.fork (leaf 140203773452463) (leaf 9372026984762366017742)) (.fork (leaf 8855513644349823500462) (.fork (leaf 1974385) (leaf 62129856946281)))))) (.fork (.fork (.fork (.fork (leaf 62129856946225) (leaf 62129856913457)) (.fork (leaf 70926084202545) (leaf 62129722695729))) (.fork (.fork (leaf 70926084186161) (leaf 70926084153393)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))))) (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 141303419363565)) (.fork (leaf 141303419347177) (.fork (leaf 141303419347153) (leaf 141303419347121)))) (.fork (.fork (leaf 141303419314385) (leaf 8892402629997261095088)) (.fork (leaf 114) (.fork (leaf 242) (leaf 7986913395)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8255348851) (leaf 7852679267)) (.fork (leaf 7852679219) (leaf 8255365235))) (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 7986896947) (.fork (leaf 8255332451) (leaf 8255332435))))) (.fork (.fork (.fork (leaf 8255332403) (leaf 7718330419)) (.fork (leaf 7718199347) (.fork (leaf 916112505662633731795905560626) (leaf 16577896691)))) (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (.fork (leaf 16443662515) (leaf 16577880291)))))) (.fork (.fork (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (leaf 16846315731))) (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309182643) (.fork (leaf 75566940623010503428030642) (leaf 2007157))))) (.fork (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727329415269)))) (.fork (.fork (leaf 68727329415253) (leaf 68727329415221)) (.fork (leaf 64329148571701) (.fork (leaf 64329148440629) (leaf 136905641320677)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136905641320661) (leaf 134706483732693)) (.fork (leaf 9298276040562678857908) (leaf 2023543))) (.fork (.fork (leaf 69827109511283) (leaf 66528440377447)) (.fork (leaf 66528440377431) (.fork (leaf 66528440377399) (leaf 69826975260775))))) (.fork (.fork (.fork (leaf 69826975260759) (leaf 69826975260727)) (.fork (leaf 65428660215863) (.fork (leaf 65428660084791) (leaf 140204444672243)))) (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 140204310421735) (.fork (leaf 140204310421719) (leaf 9372063017957162926262)))))) (.fork (.fork (.fork (.fork (leaf 2039929) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))) (.fork (.fork (leaf 113643749955257345633878072) (leaf 141303956300009)) (.fork (leaf 141303956299993) (.fork (leaf 141303956299961) (leaf 141303956283625))))) (.fork (.fork (.fork (leaf 141303956283609) (leaf 141303956185305)) (.fork (leaf 141303956185273) (.fork (leaf 9187586568371679461560) (leaf 2056315)))) (.fork (.fork (leaf 69827377979507) (leaf 68727732068459)) (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 69827243696235)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 67627683504187) (leaf 67627683373115))) (.fork (.fork (leaf 140204578857195) (leaf 140204578857179)) (.fork (leaf 140204578857147) (.fork (leaf 138005018665147) (leaf 138005018534075))))) (.fork (.fork (.fork (leaf 70926889492573) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 2089087)) (.fork (leaf 69827243663455) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)))))) (.fork (.fork (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 115457101795695841518534718) (leaf 141304358985967)))) (.fork (.fork (leaf 141304358985951) (leaf 141304358985919)) (.fork (leaf 141304358887647) (.fork (leaf 141304358887615) (leaf 141304358756543))))) (.fork (.fork (.fork (leaf 9408965512754617893054) (leaf 2105473)) (.fork (leaf 70927023841401) (.fork (leaf 70927023841393) (leaf 70927023841377)))) (.fork (.fork (leaf 70927023841345) (leaf 70927023808609)) (.fork (leaf 70927023808577) (.fork (leaf 70927023743041) (leaf 70927023611969)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70926889590897) (leaf 70926889590881)) (.fork (leaf 70926889590849) (leaf 70926889525345))) (.fork (.fork (leaf 70926889525313) (leaf 70926889394241)) (.fork (leaf 70926621089857) (.fork (leaf 70926620958785) (leaf 70926084087873))))) (.fork (.fork (.fork (leaf 141304358969585) (leaf 141304358969569)) (.fork (leaf 141304358904033) (.fork (leaf 141303956250849) (leaf 9482770506747171700928)))) (.fork (.fork (leaf 9482770506747171569856) (leaf 9482770506746634698944)) (.fork (leaf 9482770504547611443392) (.fork (leaf 9482761497348356702400) (leaf 3162371)))))) (.fork (.fork (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3227907) (leaf 3252619))) (.fork (.fork (leaf 3260675) (leaf 3285391)) (.fork (leaf 3293443) (.fork (leaf 3326211) (leaf 3350935))))) (.fork (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (.fork (leaf 3514795) (leaf 3547567)))) (.fork (.fork (leaf 3383707) (leaf 3178761)) (.fork (leaf 3211535) (.fork (leaf 3244303) (leaf 3457297)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3211543) (leaf 3227927)) (.fork (leaf 3277079) (leaf 3326231))) (.fork (.fork (leaf 3424537) (leaf 3490073)) (.fork (leaf 3391773) (.fork (leaf 3490077) (leaf 3359007))))) (.fork (.fork (.fork (leaf 3178789) (leaf 3211559)) (.fork (leaf 3227943) (.fork (leaf 3309863) (leaf 3326247)))) (.fork (.fork (leaf 3195179) (leaf 3244331)) (.fork (leaf 3309867) (.fork (leaf 3326251) (leaf 3375405)))))) (.fork (.fork (.fork (.fork (leaf 3391789) (leaf 3440941)) (.fork (leaf 3457325) (leaf 3359023))) (.fork (.fork (leaf 3375413) (leaf 3391797)) (.fork (leaf 3424565) (.fork (leaf 3473717) (leaf 3506485))))) (.fork (.fork (.fork (leaf 3359031) (leaf 3408183)) (.fork (leaf 3424567) (.fork (leaf 3506487) (leaf 3522871)))) (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3440955) (.fork (leaf 3522875) (leaf 3350935)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3375425) (leaf 3408193)) (.fork (leaf 3440961) (leaf 3473729))) (.fork (.fork (leaf 3506497) (leaf 3522881)) (.fork (leaf 3342661) (.fork (leaf 3162439) (leaf 3211591))))) (.fork (.fork (.fork (leaf 3227975) (leaf 3260743)) (.fork (leaf 3293511) (.fork (leaf 3342663) (leaf 3162443)))) (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3260747) (.fork (leaf 3342667) (leaf 3277139)))))) (.fork (.fork (.fork (.fork (leaf 3342675) (leaf 3391829)) (.fork (leaf 3424597) (leaf 3490133))) (.fork (.fork (leaf 3178841) (leaf 3211615)) (.fork (leaf 3244383) (.fork (leaf 3277151) (leaf 3293535))))) (.fork (.fork (.fork (leaf 3318163) (leaf 3440993)) (.fork (leaf 3490145) (.fork (leaf 3514795) (leaf 3424613)))) (.fork (.fork (leaf 3457381) (leaf 3309929)) (.fork (leaf 3359083) (.fork (leaf 3457387) (leaf 3178861)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3211631) (leaf 3244399)) (.fork (leaf 3260783) (leaf 3285391))) (.fork (.fork (leaf 3309935) (leaf 3342703)) (.fork (leaf 3408241) (.fork (leaf 3457393) (leaf 3482023))))) (.fork (.fork (.fork (leaf 3539313) (leaf 3359091)) (.fork (leaf 3391859) (.fork (leaf 3252619) (leaf 3375481)))) (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (.fork (leaf 3539321) (leaf 3187075)))))) (.fork (.fork (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (.fork (leaf 3416479) (leaf 3441021)))) (.fork (.fork (leaf 3473789) (leaf 3539325)) (.fork (leaf 3359103) (.fork (leaf 3383707) (leaf 3408255))))) (.fork (.fork (.fork (leaf 3441023) (leaf 3506559)) (.fork (leaf 3539327) (.fork (leaf 67) (leaf 195)))) (.fork (.fork (leaf 1138695) (leaf 1105931)) (.fork (leaf 1138823) (.fork (leaf 9663807495) (leaf 9664782352)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 10200743943) (leaf 10201653272)) (.fork (leaf 10603446279) (leaf 10604306462))) (.fork (.fork (leaf 11274616839) (leaf 11275395112)) (.fork (leaf 11543085063) (.fork (leaf 11543830572) (leaf 11677319175))))) (.fork (.fork (.fork (leaf 11678048302) (leaf 1695751)) (.fork (leaf 1105999) (.fork (leaf 14227767303) (leaf 14228185172)))) (.fork (.fork (leaf 15033171975) (leaf 15033491552)) (.fork (leaf 15301640199) (.fork (leaf 15301927012) (leaf 16107044871)))))) (.fork (.fork (.fork (.fork (leaf 16107233392) (leaf 16643981319)) (.fork (leaf 16644104312) (leaf 16912449543))) (.fork (.fork (leaf 16912539772) (leaf 17046683655)) (.fork (leaf 17046757502) (.fork (leaf 9664815120) (leaf 10200743947))))) (.fork (.fork (.fork (leaf 10201686040) (leaf 10604339230)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11677319179)))) (.fork (.fork (leaf 11678081070) (leaf 647179)) (.fork (leaf 1695755) (.fork (leaf 1138767) (leaf 1695883)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 15033524320) (leaf 15301640203))) (.fork (.fork (leaf 15301959780) (leaf 16107266160)) (.fork (leaf 16644137080) (.fork (leaf 16912449547) (leaf 16912572540))))) (.fork (.fork (.fork (leaf 17046683659) (leaf 17046790270)) (.fork (leaf 83572547584016) (.fork (leaf 86871082516496) (leaf 92368640737296)))) (.fork (.fork (leaf 94567664025616) (leaf 95667175669776)) (.fork (leaf 9664323600) (.fork (leaf 13892714512) (leaf 116557896908816)))))) (.fork (.fork (.fork (.fork (leaf 123154966773776) (leaf 125353990062096)) (.fork (leaf 131951059927056) (leaf 136349106503696))) (.fork (.fork (leaf 138548129792016) (leaf 139647641436176)) (.fork (leaf 86871619387416) (.fork (leaf 92369177608216) (leaf 94568200896536))))) (.fork (.fork (.fork (leaf 95667712540696) (leaf 10201194520)) (.fork (leaf 13892780056) (.fork (leaf 116558433779736) (leaf 123155503644696)))) (.fork (.fork (leaf 125354526933016) (leaf 131951596797976)) (.fork (leaf 136349643374616) (.fork (leaf 138548666662936) (leaf 139648178307096)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 92369580261406) (leaf 94568603549726)) (.fork (leaf 95668115193886) (leaf 10603847710))) (.fork (.fork (leaf 13892829214) (leaf 116558836432926)) (.fork (leaf 123155906297886) (.fork (leaf 125354929586206) (leaf 131951999451166))))) (.fork (.fork (.fork (leaf 136350046027806) (leaf 138549069316126)) (.fork (leaf 139648580960286) (.fork (leaf 94569274638376) (leaf 95668786282536)))) (.fork (.fork (leaf 11274936360) (leaf 13892911144)) (.fork (leaf 116559507521576) (.fork (leaf 123156577386536) (leaf 125355600674856)))))) (.fork (.fork (.fork (.fork (leaf 131952670539816) (leaf 136350717116456)) (.fork (leaf 138549740404776) (leaf 139649252048936))) (.fork (.fork (leaf 95669054717996) (leaf 11543371820)) (.fork (leaf 13892943916) (.fork (leaf 116559775957036) (leaf 123156845821996))))) (.fork (.fork (.fork (leaf 125355869110316) (leaf 131952938975276)) (.fork (leaf 136350985551916) (.fork (leaf 138550008840236) (leaf 139649520484396)))) (.fork (.fork (leaf 11677589550) (leaf 13892960302)) (.fork (leaf 116559910174766) (.fork (leaf 123156980039726) (leaf 125356003328046)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131953073193006) (leaf 136351119769646)) (.fork (leaf 138550143057966) (leaf 139649654702126))) (.fork (.fork (leaf 14227767375) (leaf 14228774996)) (.fork (leaf 15033172047) (.fork (leaf 15034081376) (leaf 15301640271))))) (.fork (.fork (.fork (leaf 15302516836) (leaf 16107044943)) (.fork (leaf 16107823216) (.fork (leaf 16643981391) (leaf 16644694136)))) (.fork (.fork (leaf 16912449615) (leaf 16913129596)) (.fork (leaf 17046683727) (.fork (leaf 17047347326) (leaf 123159530176596)))))) (.fork (.fork (.fork (.fork (leaf 125358553464916) (leaf 131955623329876)) (.fork (leaf 136353669906516) (.fork (leaf 138552693194836) (leaf 139652204838996)))) (.fork (.fork (leaf 125359358771296) (leaf 131956428636256)) (.fork (leaf 136354475212896) (.fork (leaf 138553498501216) (leaf 139653010145376))))) (.fork (.fork (.fork (leaf 131956697071716) (leaf 136354743648356)) (.fork (leaf 138553766936676) (.fork (leaf 139653278580836) (leaf 136355548954736)))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 17] (by decide)),⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.sepC 3 (by decide)),(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 19, 35] (by decide)),⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [1, 21, 37] (by decide))⟩,⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),⟨(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 6 (by decide)),(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩,⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),⟨(m.upC 7 1 [6, 23, 39] (by decide)),(m.upC 7 1 [5, 3, 39] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 7 1 [3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 40] (by decide)),⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 0 [8, 11, 13] (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 1] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 41] (by decide)),⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 41] (by decide)),⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩⟩⟩,⟨⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 0 [11, 14, 26] (by decide)),⟨(m.upC 10 0 [11, 26, 42] (by decide)),(m.upC 10 0 [8, 14, 26] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)),⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 11 0 [10, 9, 15] (by decide)),(m.upC 11 0 [10, 9, 3] (by decide))⟩,⟨(m.upC 11 0 [10, 9, 43] (by decide)),⟨(m.upC 11 0 [10, 15, 43] (by decide)),(m.upC 11 0 [9, 15, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 27] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 11 1 [10, 3, 27] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩,⟨(m.upC 11 1 [9, 15, 3] (by decide)),(m.upC 11 1 [9, 27, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),⟨(m.upC 12 0 [13, 14, 8] (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 0 [13, 14, 44] (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [13, 28, 44] (by decide)),⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))⟩⟩,⟨⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))⟩,⟨(m.upC 13 0 [12, 15, 9] (by decide)),⟨(m.upC 13 0 [12, 15, 45] (by decide)),(m.upC 13 0 [12, 9, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 13 0 [15, 9, 5] (by decide)),(m.upC 13 0 [15, 9, 45] (by decide))⟩,⟨(m.upC 13 0 [15, 5, 45] (by decide)),⟨(m.upC 13 0 [9, 5, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 14 0 [15, 10, 46] (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩,⟨(m.upC 14 0 [10, 6, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 10, 30] (by decide)),⟨(m.upC 14 1 [15, 30, 46] (by decide)),(m.upC 14 1 [12, 10, 6] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [12, 10, 30] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 6, 46] (by decide)),⟨(m.upC 14 1 [12, 30, 46] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩⟩⟩,⟨⟨(m.upC 14 1 [10, 30, 46] (by decide)),(m.upC 14 1 [6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 31] (by decide)),⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [13, 11, 31] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 7, 31] (by decide)),⟨(m.upC 15 0 [13, 7, 47] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 31, 47] (by decide)),⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))⟩⟩,⟨⟨(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩,⟨(m.upC 16 0 [17, 18, 0] (by decide)),⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 0, 48] (by decide)),⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 24, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 1 [20, 24, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 17 0 [16, 21, 49] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [21, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 21] (by decide)),⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 21, 1] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 1, 49] (by decide)),⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)),(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩⟩⟩,⟨⟨(m.sepC 18 (by decide)),(m.upC 18 0 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 0 [22, 26, 50] (by decide)),⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 18 1 [19, 16, 50] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 50] (by decide)),(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩⟩,⟨⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)),(m.upC 19 1 [18, 17, 23] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 27] (by decide)),⟨(m.upC 19 1 [18, 17, 3] (by decide)),(m.upC 19 1 [18, 23, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [18, 27, 51] (by decide)),(m.upC 19 1 [17, 23, 27] (by decide))⟩,⟨(m.upC 19 1 [17, 23, 3] (by decide)),⟨(m.upC 19 1 [17, 23, 51] (by decide)),(m.upC 19 1 [17, 27, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 19 1 [17, 27, 51] (by decide)),(m.upC 19 1 [17, 3, 51] (by decide))⟩,⟨(m.upC 19 1 [23, 27, 51] (by decide)),⟨(m.upC 19 1 [23, 3, 51] (by decide)),(m.upC 19 1 [27, 3, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 16, 52] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩,⟨(m.upC 20 0 [22, 16, 28] (by decide)),⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 52] (by decide)),⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 1 [22, 16, 52] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [16, 28, 52] (by decide)),⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 23, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 21 0 [20, 23, 53] (by decide)),(m.upC 21 0 [20, 17, 5] (by decide))⟩,⟨(m.upC 21 0 [20, 17, 53] (by decide)),⟨(m.upC 21 0 [23, 17, 53] (by decide)),(m.upC 21 0 [23, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 0 [17, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 17, 5] (by decide))⟩,⟨(m.upC 21 1 [17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 20, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 0 [23, 20, 54] (by decide)),(m.upC 22 0 [23, 18, 54] (by decide))⟩,⟨(m.upC 22 0 [20, 18, 30] (by decide)),⟨(m.upC 22 0 [20, 18, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 30] (by decide)),⟨(m.upC 22 1 [23, 20, 6] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 22 1 [23, 18, 30] (by decide)),(m.upC 22 1 [23, 18, 6] (by decide))⟩,⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [23, 30, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 6, 54] (by decide)),(m.upC 22 1 [20, 18, 6] (by decide))⟩,⟨(m.upC 22 1 [20, 30, 54] (by decide)),⟨(m.upC 22 1 [20, 6, 54] (by decide)),(m.upC 22 1 [18, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 31] (by decide)),⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 7] (by decide)),⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 7] (by decide)),⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩⟩⟩,⟨⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [25, 26, 56] (by decide)),⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 16, 56] (by decide)),(m.upC 24 0 [26, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 8, 56] (by decide)),⟨(m.lowC 24 1 [25, 26, 28, 16, 8] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 25, 31] (by decide))⟩,⟨(m.upC 27 0 [26, 25, 11] (by decide)),(m.upC 27 0 [26, 25, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [26, 31, 11] (by decide)),(m.upC 27 0 [26, 31, 59] (by decide))⟩,⟨(m.upC 27 0 [26, 11, 59] (by decide)),⟨(m.upC 27 0 [25, 31, 11] (by decide)),(m.upC 27 0 [25, 31, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [19, 11, 59] (by decide)),⟨(m.lowC 27 1 [26, 25, 31, 19, 59] (by decide)),(m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))⟩⟩⟩,⟨⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.upC 28 1 [20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.upC 29 0 [28, 31, 25] (by decide))⟩,⟨(m.upC 29 0 [28, 31, 21] (by decide)),⟨(m.upC 29 0 [28, 31, 13] (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [28, 25, 21] (by decide)),(m.upC 29 0 [28, 25, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 61] (by decide)),⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.upC 29 0 [31, 25, 21] (by decide))⟩,⟨(m.upC 29 0 [31, 25, 13] (by decide)),(m.upC 29 0 [31, 25, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [31, 21, 13] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 13, 61] (by decide)),⟨(m.upC 29 0 [25, 21, 13] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [25, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩,⟨(m.lowC 29 1 [28, 31, 25, 13, 61] (by decide)),⟨(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [31, 28, 26] (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩,⟨(m.upC 30 0 [31, 28, 14] (by decide)),⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 26, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 0 [31, 26, 14] (by decide)),(m.upC 30 0 [31, 26, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 62] (by decide)),⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 26, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [28, 26, 62] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 14, 62] (by decide)),⟨(m.upC 30 0 [26, 22, 14] (by decide)),(m.upC 30 0 [26, 22, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 14, 62] (by decide)),⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))⟩⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 1] (by decide)),⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩⟩,⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 38] (by decide))⟩,⟨(m.upC 34 0 [35, 2] (by decide)),⟨(m.upC 34 0 [38, 42] (by decide)),(m.upC 34 0 [38, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 0 [42, 50] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩,⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 2] (by decide)),⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩,⟨⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),⟨(m.upC 35 0 [34, 43, 3] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 0 [36, 39, 53] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 0 [36, 53, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 33] (by decide)),⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 5] (by decide)),⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩,⟨(m.sepC 38 (by decide)),⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩,⟨(m.sepC 39 (by decide)),⟨(m.upC 39 0 [37, 35, 47] (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 35, 47] (by decide)),⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),⟨(m.lowC 39 1 [38, 35, 47, 55, 7] (by decide)),(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩,⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),⟨(m.sepC 41 (by decide)),(m.upC 41 0 [43, 45, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 59] (by decide)),⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 59] (by decide)),⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 47] (by decide)),⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 35] (by decide)),⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 0 [45, 40, 36] (by decide)),⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [46, 36, 12] (by decide)),⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.upC 44 1 [36, 60, 12] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 47, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 13] (by decide)),⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [37, 61, 13] (by decide)),⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 14] (by decide)),⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 14] (by decide)),⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.sepC 47 (by decide)),⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 15] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 47 0 [46, 43, 15] (by decide)),(m.upC 47 0 [45, 43, 39] (by decide))⟩,⟨(m.upC 47 0 [45, 43, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),⟨(m.upC 47 1 [46, 45, 39] (by decide)),(m.upC 47 1 [46, 43, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 1 [46, 43, 63] (by decide)),(m.upC 47 1 [46, 39, 63] (by decide))⟩,⟨(m.upC 47 1 [46, 63, 15] (by decide)),⟨(m.upC 47 1 [39, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩⟩,⟨⟨(m.sepC 48 (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩,⟨⟨(m.upC 49 0 [51, 53, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),⟨(m.upC 49 1 [53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [51, 34, 18] (by decide)),⟨(m.upC 50 0 [48, 34, 18] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [48, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [58, 34, 18] (by decide)),⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [50, 49, 55] (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 55, 59] (by decide)),⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩,⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [59, 35, 19] (by decide)),⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),(m.sepC 52 (by decide))⟩⟩⟩,⟨⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 48, 36] (by decide))⟩,⟨(m.upC 52 0 [53, 36, 20] (by decide)),⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 21] (by decide)),⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 21] (by decide)),⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 21] (by decide)),⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),⟨(m.upC 54 0 [55, 52, 50] (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 50, 62] (by decide)),⟨(m.upC 54 1 [52, 50, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 55 0 [54, 53, 23] (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩,⟨(m.upC 55 0 [54, 63, 23] (by decide)),(m.upC 55 0 [53, 51, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [53, 63, 23] (by decide)),(m.upC 55 0 [51, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 63] (by decide))⟩,⟨(m.upC 55 1 [53, 51, 63] (by decide)),⟨(m.upC 55 1 [53, 63, 39] (by decide)),(m.upC 55 1 [53, 63, 23] (by decide))⟩⟩⟩,⟨⟨(m.upC 55 1 [51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 0 [40, 24] (by decide)),⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 25] (by decide)),⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 0 [56, 50, 26] (by decide)),⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 50] (by decide)),⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [58, 63, 51] (by decide))⟩,⟨(m.upC 59 1 [58, 63, 43] (by decide)),⟨(m.upC 59 1 [58, 63, 27] (by decide)),(m.upC 59 1 [57, 63, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 59 1 [57, 63, 43] (by decide)),(m.upC 59 1 [63, 51, 43] (by decide))⟩,⟨(m.upC 59 1 [63, 51, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 28] (by decide)),⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 61 0 [63, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.upC 62 0 [60, 54, 46] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [63, 60, 54] (by decide))⟩⟩⟩,⟨⟨(m.upC 62 1 [63, 60, 46] (by decide)),(m.upC 62 1 [63, 60, 30] (by decide))⟩,⟨(m.upC 62 1 [63, 54, 46] (by decide)),⟨(m.upC 62 1 [63, 54, 30] (by decide)),(m.upC 62 1 [63, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩,⟨(m.upC 63 0 [62, 61, 59] (by decide)),⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 31] (by decide)),⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 31] (by decide)),⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [62, 59, 55] (by decide)),(m.upC 63 1 [62, 59, 47] (by decide))⟩,⟨(m.upC 63 1 [62, 55, 47] (by decide)),⟨(m.upC 63 1 [59, 55, 47] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))⟩⟩⟩,⟨⟨(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide)),(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))⟩,⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)),⟨(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 0 4 (by decide)),⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 3 0 (by decide))⟩,⟨(m.bitC 6 1 (by decide)),⟨(m.bitC 6 2 (by decide)),(m.bitC 7 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 10 1 (by decide)),(m.bitC 10 2 (by decide))⟩,⟨(m.bitC 10 3 (by decide)),(m.bitC 10 5 (by decide))⟩⟩,⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 13 1 (by decide)),⟨(m.bitC 13 4 (by decide)),(m.bitC 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 17 0 (by decide)),(m.bitC 18 1 (by decide))⟩,⟨(m.bitC 18 2 (by decide)),⟨(m.bitC 18 4 (by decide)),(m.bitC 18 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 20 1 (by decide)),(m.bitC 20 2 (by decide))⟩,⟨(m.bitC 20 4 (by decide)),⟨(m.bitC 20 5 (by decide)),(m.bitC 21 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩,⟨(m.bitC 21 3 (by decide)),(m.bitC 22 0 (by decide))⟩⟩,⟨⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩,⟨(m.bitC 25 2 (by decide)),⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩,⟨(m.bitC 26 2 (by decide)),⟨(m.bitC 26 4 (by decide)),(m.bitC 26 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩,⟨(m.bitC 28 2 (by decide)),⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩,⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩⟩,⟨⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩,⟨(m.bitC 33 5 (by decide)),⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩,⟨(m.bitC 34 4 (by decide)),⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 3 (by decide)),⟨(m.bitC 36 5 (by decide)),(m.bitC 40 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 40 5 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩⟩,⟨⟨(m.bitC 43 0 (by decide)),(m.bitC 46 1 (by decide))⟩,⟨(m.bitC 46 2 (by decide)),⟨(m.bitC 46 3 (by decide)),(m.bitC 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 4 (by decide)),(m.bitC 47 2 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),⟨(m.conC 10 (by decide)),(m.bitC 49 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 49 3 (by decide)),(m.bitC 51 4 (by decide))⟩,⟨(m.bitC 52 0 (by decide)),⟨(m.bitC 52 3 (by decide)),(m.bitC 53 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩,⟨(m.bitC 54 3 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨⟨(m.bitC 54 4 (by decide)),(m.bitC 54 5 (by decide))⟩,⟨(m.bitC 55 1 (by decide)),⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 55 5 (by decide)),(m.bitC 56 0 (by decide))⟩,⟨(m.bitC 56 1 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 62 2 (by decide)),(m.bitC 62 4 (by decide))⟩,⟨(m.bitC 62 5 (by decide)),⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩,⟨(m.pairC 2 1 4 1 (by decide)),⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩,⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 19 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩,⟨(m.pairC 2 0 21 0 (by decide)),⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩,⟨(m.pairC 2 1 38 0 (by decide)),⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩,⟨(m.pairC 2 0 49 0 (by decide)),⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩,⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩,⟨(m.pairC 2 1 62 0 (by decide)),⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩,⟨(m.pairC 4 0 19 0 (by decide)),⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 38 0 (by decide))⟩,⟨(m.pairC 4 0 38 1 (by decide)),⟨(m.pairC 4 1 38 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩,⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩,⟨(m.pairC 4 1 59 0 (by decide)),⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩,⟨(m.pairC 7 0 11 0 (by decide)),⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 19 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩,⟨(m.pairC 7 0 38 0 (by decide)),⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩,⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩,⟨(m.pairC 11 0 14 0 (by decide)),⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩,⟨(m.pairC 11 0 38 1 (by decide)),⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩,⟨(m.pairC 11 0 59 0 (by decide)),⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 14 0 19 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩,⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩,⟨(m.pairC 14 0 47 0 (by decide)),⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),⟨(m.pairC 19 0 21 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 38 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩,⟨(m.pairC 19 0 41 0 (by decide)),⟨(m.pairC 19 0 47 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 19 0 55 0 (by decide)),(m.pairC 19 0 59 0 (by decide))⟩,⟨(m.pairC 19 0 61 0 (by decide)),(m.pairC 19 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 22 0 (by decide)),(m.pairC 21 0 38 0 (by decide))⟩,⟨(m.pairC 21 0 38 1 (by decide)),⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩,⟨(m.pairC 21 0 59 0 (by decide)),⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩,⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩,⟨(m.pairC 38 0 47 0 (by decide)),⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩,⟨(m.pairC 38 1 55 0 (by decide)),⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩,⟨(m.pairC 38 0 62 0 (by decide)),⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩,⟨(m.pairC 47 0 59 0 (by decide)),⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩,⟨(m.pairC 49 0 61 0 (by decide)),⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,81367350284301,81369497767950,310099059052559,327691245096976,362875617185809,433244361363474,327692318838803,362876690927636,433245435105301,362878838411286,433247582588951,433251877556248,50583172648987,59379265671196,59379802542109,332092513292318,340888606314527,393665164447776,464033908625441,393666775060514,464035519238179,85771840229412,94567933251621,94568470122534,367281180872743,376077273894952,499222576205865,376077810765866,393669996810283,393671070552108,499224186818605,21208797230,19596021807,23356477488,27651444785,27651706930,23354118195,27649085492,55572729910,57720213559,62015180856,53959954489,57720410170,62015377467,62015639612,57718050877,62013018174,195732667797568,230921334984769,195732665831490,230917037920323,459649822396484,512426380529733,442056560644166,512428528144455,459649820430408,512430675628105,398961164933269543421546571,55572861004,58794086477,63089053774,55033827407,63089512528,63086891089,34536232497912903700563,239715280654420,204529834561621,169343313154134,239718501879895,204529832726616,239714204815449,459650896138330,521224621297755,459650894303324,486039175204957,521223547293790,450852653797471,521227842523232,486039173369953,521223545458786,21745864804,25503961190,29798928488,21206896746,56109797484,59867893870,64162861168,55570829426,408630210234900743977504883,32174977212080062009460,208931102888053,195736424386678,208930563919991,477245766996088,543217001664633,477245765030010,208932176760955,204533593116796,204533591281789,208931637792894,486042933760127,486042931925120,490440978436225,481642737930370,552013629591683,34536448719079703908484,244119770468485,230925091967110,226525971714183,244119231500424,525629111111817,512434432610442,525628574109835,508035312357516,543222907768973,525628572143758,543220758188175,244120844341392,239722260697233,239722258862226,244120305373331,525630184984724,552018464051349,521231599505558,525629647851671,525629646016664,516831405510809,31947657370,33021399195,31410196636,31408623773,33021464734,31947067551,31946543264,31945494689,33020809378,33020285091,33019236516,26576785573,22281818278,3664450022650534889795930886311,66311590056,67385331881,65774129322,65773605035,65772556460,66311000237,66310475950,66309427375,67384742064,67384217777,67383169202,60941766835,56645750964,302267762492004626020765877,274910391472310,266113224183991,266113223659704,266113222611129,274909317206202,274909316681915,274909315633340,257312834621629,257308539654334,547622564827327,547622564303040,538822176313537,279308438048962,266113761120451,266113760596164,266113759547589,279307900653766,279307900129479,279307899080904,261711418069193,261707123101898,560817778692299,547623101763788,547623101239501,560817241297102,560817240772815,279309511921872,274910928015569,274910927491282,274910926442707,279308974526676,279308974002389,279308972953814,270508584964311,270504289997016,560818315170009,560818314645722,560818313597147,552017925607644,552013630640349,379611858025047785011482847,25962752060549764298613802255945953,25962752060549764190503218990452963,3723878398533908715133967536357,290175846595386507745562855,33946116849130403926250,35421892403824187412717,374784418815867902207693040,295012731564574974149791986,25962752021863400147132925538177267,25962752021863252519119547878772980,3169281252668854065077653868791,25962752079892577304352679485509881,251482546378130106297258235,311907879299243541086212349,23909610725211147211006,2416152832,4026765570,6174249219,10469216516,36780085510,38390698248,40538181898,44833149196,3490025742,4026896656,7248122130,11543089428,37853958422,38390829336,41612054810,45907022108,120960507810077,129756600832286,116561923903775,116561923379488,129757137703201,120959970414882,120959969890595,129756063437092,411265404080421,411265403556134,391706724319651455163306279,31289353326164871090472,33650536567599693697321,394124871286943072905269546,33945864629959086248235,472847183614252,481643276636461,468448598135086,481643813507375,472846644646192,481642737668401,508035851194674,516831944216883,503637265715508,516832481087797,508035312226614,516831405248823,2525699939344351588937154498872,25962752079892577304348280902127930,25962752079897299832976133247766844,2357267556681259372349974155581,101210296639,110874169664,86178107713,37635807919851809476931,379619974628471217820340549,2079954478262363281442927644998,3109892780192054758674024436039,111947714888,86177911114,3060342529211794655077980967243,110337102156,111947911501,110876397903,696975387951878086046353748768247048573265,3050432971794649084212494340434,20203726429766389912307142815322456,114094936409,29856974723800339790458176694391130,28558900489821163078034899138744667,25475964284228668315065503156441438,461828554846805744978694496,473913975381508598435877217,494455678061052546466845027,115708039524,2297839181240535331792960917861,23041778044314926414897535674814823,2367220645020199975997378335080,295012731600610359648588138,4100197654363700845708936089963,2060145022143449308805405741420,2139382855178826834701491671405,113021456750,82956423535,116243075443,3733781910583041524623104545141,301056917940763964056211831,24989077512599129068293972283920760,696978715322273208257674721511243397075323,85080409585215455019622469322819801471,5709682305685905030576451060872606052309700992,291385511383846930658562434,36750364204313750999428,461828554846805749273661830,85080409585223917500413821525277938055,278084965896596592349352329,3268312835528038054057002471819,20203726420095426365493659035701647,126291426936989628764777006963582243218,3060342529211794655077981491603,85080896343200216257398988732896514455,84567363993,116242747803,30830500685095895032031022117589405,102286266782,113023685023,102284235168,110874038689,101210362274,112486945187,301057360662582140735721893,30550979072081988686248,1709784646780773366659653855012440492937642,102284431787,3773395991840173693419877044652,696981374102783336584288512231770890441133,113021522350,2466273990020326973536880857520,110337495473,696979375635865440794415236090395668844979,66464969889521584183671066191439466935,478750269027835068952154552,484784271504135513069195706,3723878398533872666537954611643,3819501137640591805,3070237586602510439716137669054,101211738560,2198811231504886504404969624002,113022505411,3080149578105511013968670101957,3783299521305122794240196153798,20203548093857361500525246817014219,2466236504464184582819367489997,470287788290532664729211343,105505984976,470277161668759962972721617,67797605706495997883648211980384342485,3119739471842978618173023195608,3070244840157428127491185906137,102283776474,477541343208220439777448411,85080896402656397139494066357909393887,302266581756288517379789280,102823268833,461828407236833154376339938,3763492480381354750471275680227,111948763620,301056475002715806500065766,4120019211105230444883934450151,84411008364206417289128929221346529769,3050424501049752422387882791402,3773395998924588214412358717933,37192671763905632932335,111950074352,4129922732009881355041239863793,3793203041324257920268678074866,102284038643,3773381483992414502928971338228,3783299521305122734857978089974,25151445801896717317554086385226233,9817300338970708342938067867996668,3723878399419406515654096589309,10385831768338971542009828030419455]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 46548998054730198036942867823460941383992462530185063638052410904840145763476109596831851743705773195235932121660071683948665190219106477277956175852708812368133969196270341572839198798982869979180472794530263375568769621181015644578240477355154985620138832735043329249462008008124971385781511742030603865014951699749373113160523403985627320849594070577459000696623789234572271227942336654045002755318873369756956073821139780233378867544790469928521022003807471618486401953458408826698099673518519358699415398226782606577123978474668983438455360053027307931894237668498312251110715846415651514034413382976037709736221144635632243343588698939523838767253510513249122678041786148990853218914779192451438410125365970037379876584972078702407598621987005727239078655696860597717030119393062233412016903785500551140513303764252182606338372794021777252231684046329020048566255918285479294012396972944157561991399105612506844202097588933016098411380087870450412281109892161758340543493119209900028419174540346368872436934202522914010528415500569528058212863060364172608484767903612860505641274307459455392290716506000916263224352585129634281485514948192465357031254008036520687598640881918672369263311515738012393830942028635727771707158329255123813877302066043328410015204940596896269973977286704167309855850647209209102391086933952495196313675324005451882461094733622704576372256988504557133646547349605444605686762853547885618756747476304731952631542347249641184871774743285200506849574995772090412118658877600334285847042829463898579392235792849958757986552179964556739042133490991333641108223288153402765634832924645272226509341217365187402694475548455211943010998181707798871119918049744917283136462710686403536588775458580780302764093109311140686149574057730406664820096767060433681652559431325706917956701999555837714283035220559831399593367351276111441717774921725895243066117368187125554198601421459630300966186131794169561011414922314705167549081418207581169069886387719373866618690182393552507746264913741684043178326539691369724602851939825393739144567873027120993907638446064073214657624897659112894567566817105616056971131293620553811517313964144182174426241844730208957911740259683086406866711632524886456832180873376901162235046987447353162020773742067271333267760167642682202233406588949310309373267885204981242362984095781703070541274553271940730258455379780216160479105320299152032434805342467754596911923520053943605596465764404669647497847362200641375261124868168604347009467298790476949048565663306779183666187892636497506589380374193114798823211956134913214016246758895475267907681253800701779958658683421741984907219090522723850612269929820159633905092454985855841962434652726810018469896026671973546717258608980935910710239807854678412758390824314623286865497585774011632230974344727209106408932012818290746493131174427422478734609545208753049134126417043739289812427784621257049826231274815559498600414154919570479764260832983770904554565740571432242621293111841971562462258387541320910547075581666000760634693442780180015574160712748078277571239079642018970548739723115108291653052525363558916745863588493745442794145880459210307148073406992782376232008045345891881275257063419381301524179965730753659430213725043026064391646030819132951492424422197067037276328928422239049964993678548374530455910377693862959401142799902552859427425658596726966897043994817269888214836770243449663425442540104741350662586496365165727344247113937871648219835607045660689932997526109777377569684996320131144581043717407257085180823857158073557365333309002631124155000102525666072786555979092351231703475061729898355134195835519010441767716354403604211781662717881442023899660700895757140033642848896443978006526865279962436613376413412690480413186939498257747819962250045113013648837642267244896884766338203359871085962788257413026487013409018697412720609178587202726139698597823166589730123648785316174024692898890250640451201872630887972179632590999363088651235576709872198950354216611089594315580766625007910191436780280879052648438587390820754933458864080107519684468975160877904168744135604067710138619766293545481400668225857550399017073731287813232777407077567612321304568991643199632515734872631785690544617476862064453867243446824400664685991435799004977558847717917410534319676998425099364307755718663835091943472141733866766338)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2357267556681259363553881133568,1881880445346907620353327534593,101211345410,46773449806549502104435078530350984275945695023623,696982703330274003277621201394617241899528,1733320387077744279796490441226,34536232493505190302220,297430878405763610013012493,3050428136091370625695795515918,3773381483992360453135567819279,3169281252668854067275066937872,10304078169458791172989369094705681,1733320387077744297390018794002,696981374102783336584288512231770889916948,26043228021892487421968038046601755,37192671561568915329565,696981373615767788967665741560503438676510,3763492480381408740881655829024,37192960000856571286051,37488324078818037895720,3050406367162458202950262493738,37193104116044647141935,555392668548685884668290331002590109766193,25962752060549764298607202233389619,3070237586602492414317411734072,3723878398533908730519077163579,5397395638355251557166957296275062692178432573,25151356598886822673028006196384318,3179170265135377921183987667520,308312391481982579375968844,86177976909,4120019211105230444888229417550,301058836456188620449813074,24989077542822864908519858592584275,70456386216624323759461067773664432727,23041728506159402222755218484400728,111946928729,372358007887384040822149723,43204940494870398008804077117526119005,115170382430,94768239199,461828554846790351815905889,3050356800613450082208637424227,30830530399284500837729454481379940,30830520495764186554687255288386149,1938453072505124126963317885601132298506863,30506011840789780536677421177148017,4129908215306549972306515071602,479948568225676996370371188,4288379048182891887777912722037,479958604479581744309408393,400169500385016218778800778,70457359891139638563532955323616924301,110873776782,5709671416650001142816093063617878126127649423,696975387951878086046353748768250269405840,631607277945756658586032111525664624611986,115168023188,3060294170850303987673679401622,571733533401487125740041675792066562626239,14318205517736798637427507425465916086537589467,3733781910583005487027845075687,696982703006230821012279327862065770959592,24339961175909507221069350174233321,85080734143412216007620653001469498093,3773381483992360453135567295214,3733781919438559667073520112368,25475914766627096899847914417197809,696982703574227489305465605738508566008562,30830530399284500837764636974945012,114097165045,115168154358,37635771961429442106104,195868859424670205243167481,30830530399284500837703066202313475,3723878398533908688737902826245,268405146651490075718423302,116242879239,30830530399284500837764638585557768,3070244839271966393151471260446,459410555597551108461859615,3763492480676610742045980365600,3060299007143878265344639767330,3783299521305122776637540635431,3783299521305122741453168022312,115169989417,84567298859,379621450313938518376616748,696981374102783336583550534367036677165869,30506011840789780536677421714019120,85080734083956028483959120700346536754,3060318349957280364977865233203,77103986340849304360926141043612717877,295011403236850093464884022,25962752021863695313052498836362039,301058098658470069819183984,1399408592302084760433565283557361199256433,25962752060549764298615999131325298,25962752060549764298616000473764724,253892933046530587658666959617190630316,1399408592301272671767794074097027373765566,102821303233,3793203032468739777818262508482,696979375635865440794415236090395400508356,1047159841963133505918418100541923889610770237036504474679304213436589996717964118121230799858,1845485298954919294614398096546314621573519502490907418445842014422874270961931263]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 9283697815676621476615200357258470231473480693946433840915377882869331721508834943302570793526070787858846631785947819136207056817246161200212835944218395698345920422814362138718337808322950658959534163657424815006351333280852772535689032159216151168623984605080842843520967459872353150487053497784588103314158053670143946260553625209373667479349504964021466447140380471679601650595626825288748522772493894152314641277309726367620618862182255604532022788381974447427344173874262620689138203900862763075800834527888068502133978339112706729934898161780032216898489863603788759806064559099182072994870089385435332866241338746801373843290827249458097529242338660527845446186472155929233988558909246498907786178294907603404837378213988349563936488748728915358094333321512995141661160992345965521223068792558889905363559566275056285576459381039745518191827792989617511669086107690638130919338173574582932416226670351274531389211080530135019827944925837263992492716684001157028198568208325964298464668880011393341300695347378403537200897249619189877526959097961565734387863804186469466967737198844003562144064051088297221868055249563298583083755322772788970853369252007502224715715105085077539661855327600506783225641965291068525206667888674193231777413811139468887463062845925933227865584400442457471086106817770959689520836807696745431780302382641288053969911092811701287315702267672752482314354956909284484320601586155038058589366292089510511404700779743619445922105434921171341594335176203672950184985610613445236359442449985869663305165772491942775929111003502573019004522594936917465549744401743636174116613084417364225603946038307303603373225897132631749498128842638015052695627255596181849858143663362545116186881681816831184851499773056509483340295947772186275541368282843061238046969377896606458868395172873646533719962551311698238174818916612463969666867304921280295721336852146670989245646237977474545664216476691461793182963038043242138047502928070094677329384894934197452272795388571271980121520737170647790900848391789676399350373541316604577318270403043659610989515764504345354239365740669272658261084623279440585695627771471915977238258816459504147778502108311562898799661921939594868050968893046151293787034287450210138775943908513767960721597525078115296549155275500883272257608459581648673906855118077498637617104375140098703066395926667411926193505481202200737345853218260493809118810593567103301668390637581388624449082957859406063524210264840891778257073199852671136562720944559817038046849664906052677610825750971507290454856344314858439848857719402344673297754934035926423241368432353866078883734048344396630537593219756096916995056014114769136033868114442161281375188254063688364490797109787633170367855246267072695451115476386864362808695044534393682024348277715254645681213410738885527136778934946576498214603930982566488905702331093359188644671354897723678868377127905417803550129088325920607804053284991836487151389693712576611513428530420619958872579887067065541448585943719619793981262416785820576669296767094684446669857211452498051220537812139124716132012020464386501326253406187489973420019291309675297472700400694146770608976496013492066930553119845036903361667796402792823747475498297608059470216648828068584096800138)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3763492480381408725488492254268,25962752089563983969367094224262207,3763492480381300654490599134282,3763492480381300654491941311563,280497946928776285615526988,111947453517,3179160593728676871368181158991,162184964378319173067663356096038966352,3763492480381408776077034001489,374776154674522877107835987,3050424501787622185336264856664,2476177510334501825987165656153,3723878398533818651929728488540,114094019677,4080405121582948001594859852894,113020539999,86176994400,110873252961,555397985947615214663584220473437112636515,241814238730091270764696676,109799773285,2080014525801965717620751525415156205392999,4549820300882864046527025410208304708802712680,461828554846790343225611369,4169663750920776907672069608556,3070233959825105641224507954285,372366714822651027402134638,372367305118461386107786351,24340010715273661904777133165548657,4080405121582948001594859328626,5397335743342004957008384139956039195459458163,23041728506159402222755220095014004,3080149569840360739476367479925,25962752021863695313052503131985014,3070273863969513885511768937591,571731539559820266956078559138598772413560,422945295812567997285430949720411725524831383252454251288624796795,34831632655246777521277,3464767862894798005762369690348573983756584083523479799565573113681025,3050424501049698372594478257284,454574557099129818909021319,3624823851101936661010415195272,18824344290380910050531342291866781,297428516934256594264888479,696981374102783355927101626065837685216419,83086648750900355681845256572353123493,374784271350003903954097319,301057360662648111433389227,489630011036498777707058350,3723878399124258614864468776115,2377056458551455663814051927223,3783299521305122770042350179512,70456386216624325530816945786311742652,9317956058027188911068416241286539404453251273538647954624,32470161148251430589634,99063207107,696973397761173752458366480077895551161541,454574999821002989960434888,379620269776376397172643017,37192743583977506772171,37192743713720954688718,3783299521304906568672933287119,26043881735241000870702729293337814,304674690433802035743036632,114096772313,23204007592448571530990749382808795,23909826915584906826973,127895220419994674564521869248765150071068923040992,33649779844097590301922,35420667275173707650276,36601258895891119215846,20284846164662158320711406885868777,23909718829193849738478,166172485690399667443894345174160053489,696981373615926245292694270235690526577906,383168100815253521239532163320635263188547134939370739,34684040540910610683125,33059484033738884519159,288967363785980987213878521,4540129834176255227,23909772878986988360956,32321614270791040505086,85080896432399606458278514808098428160,3763492480381300700669818606849,83086648750900355681845256565642007811,25962752079892577412450068075025668,37191554706249824998662,34240472037204135482632,307089591692866605199103241,3763492480676610709047746139402,37486702611429177890060,470287197922664710911759630,459410703171527897864082704,3723878398533872701722326570257,25962752021863695313052498836493586,85080896402675740690495679971961869588,680637185043761743939122031412482794525973,304684728561435151883965718,4129922732009881355036944897304,374785156793719442012575004,6302376030178291363446097116725380501581093964830225634589,6302382017585570233557837175340035876158835502970976507167,6302376026889645026982283476804486472204994903685087532320,6302376026890314185471126044263225373888241463734165214497,769333011496466002957280494783990554273283581594735906,769334107756498472325652886396829401121438492580025635,769333010648858016323382559896924598119921870751831332,6302376026889645026984945502618988790416193638912190485797,6302376021043593925178240337707216292724347545903256474918,6302376027255421958628244768143722839560343934702038455591,6302376030178425233290050604551092504992909974013903541544,6302382017584856522588563141598766125860073663763797939497,422945295886145741448406919880951446339557245912807258345134003498,6302376023235578744971074976116135955847685888432225031467,6302376027255421876930569077213331001210102492221359953198,6302376030178291363483980357994165847778897553415230887216,3763492480381408751883483223346,32174472690159508329780,30108185147923100734773,32174472685761461818678,27451601799733551109431,34535655966782998517048,33945288098829181195577,34535439789602838222138,34535655966783267247419,27451890065298370401596,34535655962384952005949,31584104809011551475006,30107896891158669956415,30108185147923906336064,31584104822205691008321,33945288085635041662274,360275537912893099765470531,442485446296811935570007364,442483380261475680100226373,336094069753274360757032262,319167042423459685991585095,442485446314837330271343944,355439244338615427194230089,423142632894712303955416394,423138205676134613663028555,51629064439226774766837313513523046217341680895974649820517709,372364058473490014717515086,454574999821002981101966671,374785746963422407639733584,151133585431458815287268689,1198400920284492276967687263570,3070244848864345375677988148563,1267801729533547841065361478996,1257819624170995367112986006869,3723878398533908715125376587094,3763492480381408787059264886103,3763491271455481050856539723096,2773092083064675681564833224025,3723878398533872686328894494042,3783298311641415378067088446811,3109856503562975099229216085340,35049271596843900279592537636476253,67796956609947007405797159546214552926,493256788495342665231177055,493257378863210619048629600,493255017607924786206938465,483583611051007752809289058,4090301394983969988251246466404,4090301396164705704361229620582,4209143638755366494641562391912,4129915477421837873158001595754,113023030635,105504937324,475112864947218479671547246,475123491568991181428036976,106578023793,106578548082,107654649203,484794307758040261008233845,484794898125908214825686391,108727866744,489619974782594029768021370,109799249275,769333010827285758641566684634630346027484699578766716,769333010827285758641566605406467831763147106034816381,769333010827285758641566466757183431800556317332903294,769333010827285758642134602007052907082397421807768959,769333010827285758641566545985345946064893910876853632,769333010827285758641566565792386574630978309262841217,769333010827285758642783639114369760535963733848921474,769333010827285758641565793310547915304131251180639619,769333010827285758641566486564224060366640715718890884,769333010827285758641565931967086460516277560911238533,6302376024697124934803677413618594452119970631477833405830,6302382017585302510260635098599891695429201765292410049928,6302376024697124934791713388100869233983656005270155826569,6302376024697392619989248391630298818516735432935108154762,6302376026890091090889573381557113106985141604836214478219,6302376029813094365551379218043710934931971981741623514508,769333010827285758641566377625500603253176524595959181,6302376024697124934791714037137976550837109571582197241230,30255578934535570724239,34682797512225863112080,4863988760683451795,4863953572553266582,93912720721541703105849649812495855274631185208729,93912720721540372904298203921342771118102843135388,301056326636048318546351518,423138205676125801732085151,1267804147680352996499180033441,1198451700629332496592531133861,4169536812676645655879899420070,287752387290192793398777255,35420883269812655396265,494465713594297782285440426,51629064394323232595462396267230346063395100622450123625895339,6302376002772102430022429276438419248276476214772140774831,24795342688717003560372,166173459780896683451945461498086233525,291385954105665107338073526,443690829170483356947781051,769333010648858016324275203796932185845503932054279612,3723878398533530386369204688317,3070237586602510439716138194366,35569448322215824233920,28383418785920231291947457548428090968587181171954105519542089312879154626,3070237586602564485112032073155,285340734711818994744169924,6302376016656367984666006999561599299197792245612102456774,2060145022143449308805405611463,2436534410725430145565474788811,3819512132756706765,2525695107773648276458404779470,3464772801015579668107301633638166070877553602068488671182602156021199,2416739461273719756116578145744,280495733139332452742370769,34240472021809630516691,37488252071820866033109,6302376024696500421371345544598306603354388043213914936790,26043881732822558899625518589285847,212695952162173332051800077193016939992,20447046011897116604632826269275610,34240327906621554660828,1742414542274605278140960888175974121739744,3763492480381300689674971223521,3070293205897184004040505759202,3464767860885242502506358615307349256634209416933909050733264164623843,25680461966938727683557,270825064199759061132023271,2228560484715800079741590738408,85080734133505068915752721102109677035,183777976401605026627982828,2525699944067294602927847085549,6302376027255600364592491469249170721138012284304155907567,37192960029468036306417,249913038346299138246847887147439756788,3070293205454462146271476520437,167502525477800362327216208234809529848,422945295518271976178755829553934027400431439663727679807305979386,302267467019820483630142972,2347406355559875410397355841021,19797979187983104072231030526088703]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 106542352011309952361341717784018358792991613712646560897154187553768528393973718958575914650337177953058912688478489207222264342764627592828376620916387005356379558087498026586338215788198858805856302609934092330864613663870154415671101414153028794100525353338794389335030435318651213825089767053456452135639903519929607500376765070914485614279794040955664144707750467297012540364769937211637627766581435529206994504062406585207023689549010630040787510243309902402521694660144115391520097911647950190418522760489615295435982337525251723294113469504849113215629367209541880466924966776489617506398642207711501637875238337033922385390087724970977153804266218294462427172975477132038273449549806328499757703425905587922549153384317151842854004595468271223083330240783403179957415031621083016567989881675278013839928886325267265224875702785781243066931895972643576690248881783119974422735512447120026836661780404055035412112525937810042650358610422578376633654187782403468999966972279718000221898627438533826742624827827427126685965606674169662335042508042593216974945790378150654227176250036346970035515216528142726603158257695737058112942797412199887675323817342115639848343838726605134909276393135492812559099484023137304837819106325410829135242562990608013611274290548852681047457971160571758502634224856365938350043284807340068418996277113881899504160565127589885738546647450178100364362753057154462784596134464884538140624888414724663110469004917335149351074597547629723981862381171808109471999178968957567273399935973297295292424183746008735669429057263580972268055625093922841520460439089747720264033470692284804139302977247630813175705387107425628802681171534972962293277539786734915106297305033892145998351383444257103855514322296532248126688614760319895192066984282323324546331853603797029726869090252293609557558385813287197132711393525470460832383364142667863490045819946363990596705555773085941952847498134603496807213503458053264373775820383844598392743762527920298634037323857791946137395924527078820932423199672905528982949602911456581665451117785869034416923188187471487427597079760222561429889152221205040137415862029659646078353331369970795477485339722108467262768423841108976001698389258364096556427169211342856561357218120750727867620701037214758470464489065424502985066915150960709704011019445732793587027515987366507090304585057564145678080363211827697874996137109978022196850823534414834616593593598359198825392289168930556722571303954439653582796064629079537250564021029257020604399982191327846520635151601307202343072574499594635691747875753158237104436821682392424801539278787870892179849887600430485736287411860177605774279181452191338913302024252690809702858048307816670452069573878066927001870213240989287592389076959185484291606757677347628209475789242193142043446758134788367378471644274973553508931420733174853630069142421538359591150389082816832276110162562731975576682048669200661471085092023901839328322628474570861901455194606277145704392681167471653356211037393635352159463411823148986550749613383225296897989815118074413888943043240479654150476044122046286614621834487022344875921662765681020015048312784970499534609557812058461103876577547015704999004737540072591039244958266283189489456561355050178688247269505427222235202252960989412956871763454430070068490146989879411571652638770819523203964463958407489376725688000346137805184440070019329898395401834530249916675782740405294828416598776462872842983022247470686043473421745334214269402497286324966429782920754419245095639187969486360893551343731616129187062905592515995905265697745577410645137193038997727306933964872672465213613709426663916938465506296561695327358669556502692345840509021064247720104829919121621069915463964450486870230316188648113480608036885150864693207436518794480411591024915616395300879104865511213759519734134360871467794039140239008963553823056133655601382165608)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2416739461273719753907621893632,696978715322273227600782983254887592302082,27156778182317086840324,268409573888093161519683078,287752387290192760381085191,1049896470536797712518548264459,25962752089563983969364895201007116,162184639830051325739460439622682809869,422945295518218082207879576791057276085909013959314640376702080526,769334107756520253055591808124802488620886047113254416,3464772801015579668104743291838653119158860745789652809172863473849876,308312391481982578569745941,383169562539996314090547665756871221550233069853808175,10385831803404903968651367227889211,13827670812407430321789372811158974516642256444,252563705030938630862968020451947222589,32764300128355721909823,3723878398533314149815147075136,3070273862641348312204681221697,264782796933714012697237059,308303831273901288814614084,34978161647371867461189,2416739461273719729718365951558,3464772801015579668104741329345847740413504125264221951944711063115337,2238410805652363463629657445962,696981373615767788967370575634328238167627,34978377824552296486482,290175256011325970941253204,696982703330749378297483459456909171988053,1388519560130853821529954436256943968491094,166173297343346817027320409715485775447,696981374102783355927101626065837685741144,308312391481967185406957145,166172485670591416561234960056685762140,2228558066273847025726294824544,10385851615277841612275916682860129,2545509405499051036976123713123,277154422952952319775224271699651991143,3060342538067312729345789695592,77103986340849304360926145442464536169,253227345304788505297110627480798631532,4130054505367031299176216270446,443691420259010822885676655,2387020430027524740010880538224,2416730997464582686614689027697,3842681951956134581177951196787,30830530399284500837764649860339316,3763492480381300674281539540599,24989077562165678022353925388539512,696981374102832879579058226062518505870969,10385831797359241744817104956593787,680636517184281176642360187802761217316477,36601709328421623699071,3921925832277013384419533461121,82955769474,275660472618516384740185732,95841588869,3109858921414632362678089488006,37191734672094974875272,19148892559436573398894741836928649,3050424501049698372588841571979,22717170333585195676965467746670220,4549874753373461475668332866597104210155804315,4040787420632753455921579234974,1125473186273193690495435806302118689965776031868655266,117291216067217618419757989511375169434893341103801,2069121502376488532258625379062502541661884,31878856388623303710399,6302376024332240196307174995820829050031355266017447024321,51629064382348784260723230380121259087940804356292803010926274,295011108088942715088803523,51629064403304160647498946532144682866795336690400890652104390,22068380863841420033864592078935751,37045314008291889780425,2357267558304572857436169508555,2238421686427551918456736683724,5397357526731373475494443725714463767805499085,51629064382344762990109470556703968796936148417270865298626254,297430878405763593101481679,295012731672674566862411472,696981374102783328122250460749541778822873,75529227005228871135702049142757231277619619600500240580482779,3464767862894552728645752187681860830834032211546172308454793110525660,297428516934256610371114717,2297893588806168727225953851102,9367750261732389772953193393514079842361749221008851343073,947429195426357972899016057920064030119670,422945295125899220457565730669888632964425145308015131625488553719,51629064253620082832900631588450144017701147734703359470245626,36455018197933184128764,256315592694814884812986109,285340734711792596531975934,277154422952952319775224271699652515606,6302376018850493872058368912704326338886994900106697676567,35126023839124121130779,5149876400598238099986407676095531736466184503417579566623250226419492,32764840562511371802406,297428959638095568348845865,696982703574217583366856150860193460918058,2357267556533577324573147830059,25962752021863400093072131648689964,46773628212527706754082531005969578700744889145135,24989077512599129068293971209983792,20447154954256206821151155791468339,3464767862292147193320167885001939849185725312609247135264368109721405,3119763651097492908273138931518,696979375635865440794415236090394057905983,1372184672503469469728330842999769879418688,25962752060549764262578405214033730,117291216067220941489717742448892825523170333366107,14317775396168736609713656906336584863557293937,3109856503562993133419739551602,213351479155282395716537784627931060111,10225193418219527299371861103900852836386578946086748231587,37635375470916039350180,193451598171349688572155813,3783299521305176813237878626214,28042438110221288937384,1350394638698753890551278301098552587327403,422945898561472125993002602678879729070883113348125331559522670509,290168320341799025710208943,27156489905753658496946,680641837260320210849177688211651086849973,3060342529211758617482721499063,5397395620408969733193057233077596967095441359,1747775316915128980677936634074284507207648,25962752021863400093072132722431969,272040040677724198036314082,290166990302589735440488419,35420883505112438839271,6302376025793741855418807852738267929235193847044859926504,290167582453918325531744233,25385314167316786223083,168822178809387606603971444087015479277,51629064334449162349999515993616377824692117907612030886385646,14929656121781454110424799922886641,373576969978889226459944946,696981373615926269470915442552304879704053,10142403264407387126731452154550262,3464767861287663775134653561810575971776039956041966952832153653516279,696982703574168047623575859793126546118649,45676966728519847455252540986664868638207768664059,295009779833293012843763708,3763492480381156550297638574077,67797605706495997293460516603259197439]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 29232932322604712835283625369131903504743212749216072695525448186925742338073107078606159601287762231633404684633090124402533194720983575441287258042891777950288488932286129060343644846853870060490728274472302690885445846024245358448810100768791839700511489415335269525134972269303165284954483783506578434137102114722903432717162049218255373745264599630949075916230788940626582133353236775345598614655868296525529928125677606749799534616145568359529542949420190589087198367845747948904809826758791559529879531745011748614290246722674500167398353534477266071199593321865100262535914606685460252215788507271731170977013007839234757040833854805912812260874777608166362094729928911234943299102411662316216026251566213738414182455010484139856446017847338680631520569457321222360802474335406595377576499979784737760848275150776489453741216962168584330340086397710744801727518680399574178206428061893148510765405132242607749703135262672167854987252087240596733890884983442885496860723651640064720741385567833450838371466433767178658797997528952079079080465835741580191554820592237769002777608560873509658021008132630941345927933209790568413871084054502800316688446620922076152460017590756896093034029927747953524726366497664585425266953513296050272976538042508899415743687028270707283360202009850933488079406583966921658192882345250279993093443548243445142492295183289211999206541766197813264647028953616503033816299809474991479867213783151127775657400224877884736409553524103385405132411521773608123760736894308176889758145139616368037191650382129032720544664784613087856907690035379158796433431622760691756163876598267975732528742493464854645275050486503643970221263051492368535284999133140003343612452137634857409891156929569506905168743396361751442882990291004297053715136233394710313571424520712345627964703262969042453808278013376117127327650014224148645335472407519467347127451338733888711174779943942252330773329073424034087592355051213430242587868062748980098901187767372464938894422781711755359463279112219341832212455403508082066824206650667645269331614655490224419888860622618600521908300439909976106823031220807995789323622598138799126307119428291513944436510869583022870239127425995251339484535697050093083560041468889088258220371532588592734876236494099148399722644118774624827483417633199203155034208738211522214539740169105502091734392004878486520625994449548863048070414682084963149988809325927217575852941209398780068936023327683813957518475465868934596696770306530141864505434252887407959415547909596135907023777527104606271155067953579378103863720785860323382266104982542180911233601492071909776464528126466657978739192557535893147396612364148063034279617139500777060166730139609613843817464336152046734715039555864880908216404261586367690614670233115974012420305864534720771961488680706941166918572645755628843252824301202857608497178845884850993373372807339902555961767867051680028123858898372141780414246291776227891277300964765419291464666391526328213585536360009593820062847521801090041295215572620301065911085316359326438207255427178735828199901296191409999725764868955391285746966982608604008549491720269116462252435392352350495352138356433661159479039814869204489688769717440756556417343445456341454914945282445781430967162790401933720006795949202515009899641779775250803059339237669615394549075302977232742464599698604871970726110998850036558564950469)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [85080734143412216745436372754323118080,5665069925587676673362733793092482113867028502,32209664903508998459491773013235735,696981374102783355926363648201103472465944,85080734113695610434880810926968805402,85080734133492979066594167933251491872,166172729079313701009882182610144008225,2416720116099134423836301367330,85080734113695610434880810926969329701,2297859734160186512993977931814,276876482852898333780482087,461828554846816746537981993,3060338901991577922423774582826,3050424501049752422387882268715,304684728399169200084916270,2270449032992933821782380903406934020233271,2287990063768852693607158782009,35421784130496021436475,301058541308287839143499837,691536856231969060364920366684918390986815,307090477604956506113710145,280496766211043776005380162,25962752021863400093087530717976643,207960034568794951560468548,31287101203049666484293,85080734143402544010713867017989527626,5149856654543550161683992724341387257647420915510355088554293553469525,273244834714925284021344342,3763492480676610735434146158679,3050424501049698372593137064025,23041728512206245164304391738005594,2080011867345974132072969990744461946951772,4050661917871631396599383660638,3050424501049698372587767830623,18243686561005654557808087485114705637470836836,388084079850297963568535653,3773395991840137655824617052262,85080734004727866412416634278225385575,37193104124837518547049,304682366206947704148236395,3763488853161210035830299433069,4169524714710469279939035863150,6302376023235935578672322949026462188996023137849486252143,17525824341162468728607610947967090,222466703393909317098969204,51629064439221658975649206485106665190384407977897604955412597,6302382017585570233557832064172815755937888668263652431990,74445774203715787254945616538280204407,3783433726238289540885537298553,769333011585434860842979310050114308928796087336999035,23909772878988867475580,658861770069454310715328574237959507875966,34241282748907394603136,374785156793719442013100162,3763492480381408725489834432643,769333011585434860842979478409959651740513473617893509,24989166711981803550128392893143176,3723877189608053051911195859082,696975391846130435672271264922239427549324,152367255374054305724067777887879167391407429326991,2227012519653604516969650643044061765900432,85080895838114635599865756829499791506,33059303711606328694932,25962752096817538851015077942565014,24989127097901136677734560738089111,301058836456188616423282840,577178715886279451109385750502753301633178,85080896432393560500852723380489984156,1842265156787323367406785075358,3109856504005751019983640271007,85080734143402538254627158878934440099,51629064268589147844043143000357048369183613312030768714652094,14273789172849463347285732741715561103900973513,13738571288087486868986113219403197097029736907,3464772801014230901397731858080521463276676172206015898363202838108667,3050435381382074904257051630076,3050435381382074908655903447549,3050483748007238471945457146366,28042221823074124634623]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 241336209306662463892580317620801308439429306880642989646325359922873926851647743524283208529368408504513189745617847629866177889601175132283870890153474541114221756038173779798822866847454567144870858895425649200322810861473190516010521539383235322553878641203967289066688719199889194199223454065898311290592230768216634776712030845395801928672077373839025280890837186433005771008924950305849203069157077562100273009371320186822324697422354808969145714980184276899839852372907002409421861761669957484353518587566320021641152779046148441888275391573098728607238924472044323929809506117791480045603362301832282015677345276191297710273277366513487007621925850147696151260997321377265352320158971007208249333539169857771928295263966824234091602902190090706040372179289809149418000322885392165261037232613142434403180600685973809857224790383162150289845296855882456972117069128149964204287087937526948069458389369994630641796065569074322051198385977144549352663365026392054877508891232896918161508028086186077833204515900756652789802851445505599598178676683828050152258605236824697618880871161197494190348824735026637527637227392062220162895308446585824004583561267656243469936404536859375163089076855475565591351572232040505088049830979738647119054246943814298644098403559029158955877453491718282852332945642623629117692523117391372978825877585282782054555745836565202387572512122754706435724318790398149130011114397381360755268138510558846890993980036994223308181562873522443234778765917422184712906608996567526370827710818446180325996277597920716916234735959040946905978000613512879907014089543054695104815736580518498625464930483053229286332616207279216149382493714947963230828385649322332825393505774895057561914657761775449468069558995047008820120999984492098843119355876401505488082023032544889801189779036510085985077169155883903887543122010975605432125487625658308419864643010183096611689108772909176826379011175855286162349697816573787547732445800411456045280995874769453071853972311557203489990532650297158888583369669682201409286800795646003830558823564167751240180720060494955315823121102616335839243565571203825226668794371162482960003259850188271730056608683153258719109843957560310434696645460836358304125443970049852678519942433588938413250205881701380623021723802121402279424306556011441789765361412805506571975867080588085761139519313192000241942136163604988686942025048917092328416396817845386534941193235284659396644892870911049116972246221910086968741888235345867604905801357744212152382255186714535383057457492731039537600844499434561768156325891084188679186850334524545895109206272219172241810273719256746897404806947856843648775191582981234057327956361297674998406474791019965465280203266626144411372973019106759392458522443465469111927168640944784274287639090902824709370644506662873317294966184253051405925810023053433275841844266910129951669507553738744003217426539945799086545480130203644259096243818688430331138109825795499504873298671206121934312063297123659750297994420457901975319781366892430715033128292936707783619543900359262131608038)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2466267935355065087440246282852,229723357652873638582655742,32617194543530491058943,6302382017584856522585899980078264726612444651681745902336,28558900518836120726619945607928578,25962752060549764298615998326020868,5709649609331364317484795047654022818803424008,3070233959825051595825124317961,769333008953767237723516568474303711386324423788108554,6302375998387329903642820446537470850509938417805856512780,3763492480381156539303864474381,2060145022143431281212756728590,5709649609331364317484795047924269582771231503,2416735833167915194939288623889,5709682301693920647491898338134494794155170579,4120019202840080170391631829780,3050406367162404153156858977045,3464767863899281417961938503916133307062468168852148613715820563831574,3464767863899281417961938503834465539001442937620938707932196193082135,3464767863296287266651090812966976635800988821533676176616379269421848,3464767863296483456015529111777033761199180534573197115723584562436889,3050387024349290319090063022874,3050387024349290319090063153948,43204940494870398008804077116720978718,3367345621852282959114673986335,19554233678300153756698561294375712,301058097577487400984386338,25962742157029450015565003040398115,23041778062448813709110373809429284,7601558050696443016214319091137970288889610540590601214762,25962128096456822802563099775245100,2297892374567020304221400701743,422945295518259999903588645246720373516999963009452492993864833841,2476149696628070683185024572211,9087618902005669670419954672147253,696982702843496172789538371354309520530231,302264220284781517201021752,10225109599637741990550980380364518357369782053277582629703,2228552017806835285576793922377,25962742176372263129407868882033483,5665004573425161177170812983153790784528587601,302259497323715728765459282,272040631477986096472169302,2466271569364566459110237281112,37487819466748268157786,31288416254140858669915,212694653870081251430629978591428778844,37488107906035924114271,20203716511738227131250996690033505,6302376030178425151592374913620700666642668531533225040739,51629064439214351199853609588148169067792207291018987220933479,422945295886112814179083016144370349310576507625696153925225192299,302267762492004611255802732,493671858133208324219337674613453370904007656660679965088390716273,37193049852944377846643,164841797301674357781497504141376494455,256318840042486368486103928,85080490189924980418096507144166087545,16950254236503935526301952709224730419492756346,3070166259093691409269766527867,3464767860082288389899128668674818277195617479567568189711226053237629,36601078556172282927999,51629064346407898649906070384878627179412964186890530846579585,696981373615926269470767868599715203160964,74445774203715786664649797383481400198,3050435380791761079494198991751,3723878398533872664338930375561,51629113488061356639425003903063596257802801277625628611222411,459410703171492704633396109,3070196483124643542324197759887,2515783121436420671368144133008,10385792160306032874741118528527253,34978125583382422363030,1238086335248711590374569450391,3179184781248305345582339824537,3464767863899281417956091783742971982635074417575292676722887479958426,3464767862894528247629579427466203338177275602424806149818993500658587,478752777568851908727479197,34388009943404070902686,3070233960267827498993537194911,307104349142302925967629216,3525801946881099899862286212001,3169263123504034417097611058083,33832327020619486815331351280917414,3763492480381156550304350477223,33060384707474399075241,3464767863899232354158291664972533515952211681194139898452334785502122,20690533973231791058770271480028075,1388518230496991906639430156033233550908332,2060175245436675758910058470317,28383418785920231291953443860071365778829692508297423110874308120987737008,36601078573765005843378,34481304692310739782947567937330099,2268149173217337386396398394292,2268149173217337386396398689205,308312391481989175639514038,10142324010852117916111627854060475,3783299521305122776650427079613,93912721124490528431615030596557219393981161315275,11463955191458666005056953522382587352285354978,348877501113861658080184774495046005181327424896088874178950634478,455006387322800508447151983982938170383640410735942655]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 110196077783195375518724418965369141177728889482248066983383042045616745830528484413362442325770419126380143461815825611622819921867324222504950788981932228650771383686135867443597539672991027519482310791239766436640455081819988624121433333097684169871186935634324627068205679383306961929777809965836893728911056347639109533383854272064914504669330960371449195773441186357471896806497032405089087063221500026441837850375260473444057111801681520931746299526304139861988374485045794805346313299893231697692513795762610748538426681416828267034072031198497230882121733342015062095283233594076224202762150069592582888747144083826314681309837025632618500487661791927322419784433843890801024355334220640255019125769087304621811926485546302776314830984682142302185252719085157551936377190602570515799261701135353487540841702476576021705894521289483276844721241709957199958912670311755832246370009905131603981484138467294411740203379676897495980976333420271482487220534938803316036002651153239046294389676508750570750646018256943881327458159094945090685744616408425924451395696744838140685103348670097274859625191749221020477810834580653221446140535969378081931408171558864055846566888232355304123828823106930075768418691912156674793501363812371034786806720792794223274417854278968096717002296624593160360787777766526576544466214848873633487515562940404448992804907935584411340770643478545733148081172901676744816189019835486670874387533811139139183224094460788224197402761005087669887378334420319773142253939051788021384660171528843889032413035893973858060916046326056219780474714184003243195356528974468509497448777908633374142159919056512199922058642534459363461330410668135372253302019529526235062584100495172117266366936684550146388739025775462640961908658495215382886426009627489406591703403791946186011003799464026685215017951865839603399785559312176888103322026957923735838281160050515967523996811325394976169304908167848935118199695557050737680904603950007105957607642132144945643794296494016750661744270505010159859476701185756688020202919996838339328011718681282734010372358711304796260895543826548753654779995039890151528153358614816049163014518613917785796688080576127983686905208824421038826760973237594217299779815715094201984561167497638115419861166569228896585628931295722928410729360591646919607342335299527678914777304084906100614372238645012940916935685741065342502185697673651353511949745306714460214858372189003947860509717216848056457429585833483378056121276055697201212901807658674838951103724516958327241406964001810730243247527754545456456317111570163562448000265057357676468756051169704003918150764496336351602040436894122176773442124724288398581422675917852570940929803104969356275700496149258639027560892833463070387007919370354188649728637765056560530585206870852328408410137266404194704529006976363535632735873957732410611508483281874080447746818573993984118172866437025341724004256620329386113657850255209588311710612389906046466634965760379789243389837519037046545933359670686051101256439529652989207384668060541487197179627987639559628175321637942750766648086359396697931925862537703840306411677056571219774344)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3723878398533818590357076352016,25962752021863400093072132722695185,93912721124490528431615030588440652001548958604315,85080734083975374691255843334925360156,36602663981589582617630,25962752021863400093087526690987039,25962752021863400093087526422354976,37192960029470452227109,30698553024673011178535,3050406367162404153155515980840,2297888753102746234897924627497,3060255481682175350000681491498,37488323869908681137195,37488324131594596031534,769333010782749611098936191524415794149391971113671729,29518339688731844582450,37635645810052944600115,769333010782716938678694070453762510708459148455877685,36750039923142027222073,6302375998387329854638836539932869822101735429980533201978,51629064430245116856131707725648125174362994810905704138710075,442483380261466868974722108,459410703171512495842434109,308308554216915279507201086,454574999820961199659195455,372357417537512892522470465,272040041236183747312163906,459410703171527889005485125,308311652477198167364377672,291384329711228145885453387,372367600176287969400626252,301055737187024657055358029,2268178192159897108293098445902,1267801730861713414372449492047,422945898561472121972847292967674131045265854279007075147799501904,3050430545678742395942117088337,2812711000024906160495431031890,1109328479248702872074074790995,4129922732009214690340228734036,422945295886112814181625573328213532471537257520124328159612935253,1267792054142494204109090364504,10304702164990592434862950156377177,8600633083084024112648552952437850,10142403270453049909069244167625819,33832327020622881016240913838644316,20608176124192823071773857920719965,10385831800987052239343518724267102,10385831800987052239343518724791391,5274040587752291319977939710024800,10142413167922388783507020992388193,9087618921352024811390322480585826,3464772801015653215919910854004111110752595095842035866978724340472931,85080896363065285472934564519535352932,85080409565416877166995646704291880037,83086161774936595842370646887915396198,85080734143368688774363780433075674215,115652977957319088488649421132820257896,84416120135610193864954839932163857513,84416120006802767036113277992681086058,277154422972770233947747054236986678379,85080734004719403193737504735049456748,253907698650631607918955630976775789677,84416120145504035689041153405901118585,70456386216586847059251190246918003834,85080896343200216404954926920842091643,85080733846238899944036504130804292740,83085512351595613066579389929799949445,169496854308714830139764693340192054406,696982702843496172789390761326740383603847,15612209523925131172426983630989572082039037064,14317775398827192630992840816747663542198672521,5575817938813371564616359048522071755047771274,5575801602602520441315007444661238847437479051,46773628239745643809881306854939173011306607484044,1248192555934793988723529972610682611881254232887860365,1248182324174529051580930222212465619796093981994130574,299849172784620909687479440,211586961295173613380836497,276871612173775768615230611,2297839181240535281210862247060,3773363350105066233696604527765,9317956058758073430759218042018397655946250032988809206940,76337109623497718657709129788471994581515032386769010393488542,422945295395687296859016945626082737616551770105958328773655829665,85077488393296385530404268844738583715,2436534410725430145565474987172,284125167091472341098667175,2139417916241367092773257387177,2228535090779325331316591238315,2228535088418015971499210841261,422945295886136760520131739725874047501402734206003674356950932654,28383378341062511347173022734270954556523102355742900461348992831261154480,3464771155510850677452319333593992762319727829036226636909644430089394,2387033736476961006795447835827,372373504827760416759913653,422945294488330196566900018342925819676375400449916103080329256119,232516634817191634612505898839571529472326619607623784566842975119145670974651,504140810923327572298603708,2060180080992452322434877005006,2228539926335264039821157899471,51629064382344762990109465239791985657272656802042624177249493,691534862065506381993547226121776928300248,6302376021407497251177040347754278883093635262815499197691,299838396859524363171667198,15416364608281867225941056737025279,15603927209212223722333267269633277956386272841914545241990521634261262741744118570242,422945295518259991863857714517741763521969736191550591714372525316,2228560484568226127152182828303,28383378301563169769363002752623193205369821341510487900577525622807371059,10385851577798189617084234124827956,1383019204703864575016562316485651154083125,1743228743095197694121862143287,1904776274300099827567758817077831297959499059391628666752496007676793533764640065,1842262738935684133750389153091,15603927207402530454467743291119162107715568168522877532964943600220870378353157119301,307103760846097398615809351,37488107697126567353673,37488324114002409987406,3109858921414614328486222699855,37191734672094975073616,11330150693684219840341403518062067649908251986,10304078168249422613473980783992149,10303978863749071702000592935499414811181522266,308313128414886849001102683,422945295027807543452139429008820086592918626755353670697347882333,149553565999368174913347941166700076388,28383378296623039751112141409584633905394066764934667235734132878054694260,82219369763317445609812387722598224954527704194427,3109858921414632362678088965500,139587412267650652500119470722310728699917186735489,3464733303481390223291228844003760903765857068395966640536440334622105,575683304848021320431570450816746343382716652153029577773749012199930645935021705894300096076089383624191]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 18912870373160462817443915288248014850420836990059281067887157493922632228204976229349799306302630596813541436225262474475050057519873715259463945770337736932069203033832285952308031569792948858801176637502401099191234883355858152345294627786021530513493620755630484614471564725261894444579178057234978751615500791744890525445909408976363473266302867478976756507042316761685254209372802939197279409206887587218870587528027066118061041904453230392347309438380277272330285374334351853512628917712398134662092549172903056199781496507393030210531261694365788305501351423049131836186516370129493973893155802930099726885794556065870706650110744941709679646768755949969587077060989874799029940725230387373680623872914800996777423487123727600388387283878102468262854698658710922784731878406014329992567621747740245083269468886252466413539616857191106635786043242639846159310837159082984989981779200459228077380238807616222479899404358904551044325223095281103128502489227490963643205754560160636428798566782933665914082302622367094017034491578385709514635431966632370752851368082975931007788923524511755051972416610773546004622846006102120217614457194379369237535498527469992131127696899645188731171926188721598256117103112485175519794261133044772315520500744304607388933975577917939635355257314537244425280230534819540311540058807648575056924286629980447810380172642137514323059666084719702305388609518488661812838743829871996199261938900429604799714506106955823074346690937299522510611610323305321721395277133527724984202410553426830908495090502476742329400262776659666982297737289339392576068026374609914471145535474414165916034276783177430858412258008113658184011863613131555854230878363612105070870561391926967931135508804232209024417156814811136780625553524470535850062892917396329350740840226610628543962803985691345330279196803992670685802548927745548747151853748100837643628272477727296963963186562250369497493144724290613845194798829339831241003718153828631767216452667478967400411969001775770082412069556323848896779577376383790144229655043800594715057169506199689561380973035987534220729796833525352966200622325266680283893312061844955575895401602468994915458771047718169928036052811590043886704591940860603222358808933121363907440640708617199367768299940820168317478274269179142742193315445751362823110006954412220850607521040008112876569966987598781107752396355049242777508434577490426256814630162348414128538905761792204339612297802365308844572164626610599455455736614799308569078088093330623975915700837980816659866301161033820149416271717150654655641379918879368349718180730289428265342725206967426061716535247790002337969019015151955879513191360061416261480841878798979487787955789158598826204529150752395634475707040884430805403306470568261073476944058576936681631590254139639483748171297456500687789617176046755380837627736592189875572933464040268739838089829581948324394547937963014168428120350561438888746100033911230739185275398547467887726272677266437270776518250477409316895699778559264252818384061130873190968626036404968818428617484118298089545418177269443738335285014906396843780272170055430129717123529464179802969270536354632609262219292717356095281618000463998681540594713719074100735129062141586856718916003059767157362898373622948885465695494370928715958262957854119428108)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1904776270655789028605135164750156000535433696522771616097131553936240962805079616,284121477454383237738667620,37488252056408372059749,461847149182795861154799208,28383378301559955844210683683039273631208453349484962612732787215901138744,1128483882054815427291976250097356114758292156196822861,28383378301561562414417097095315230120668335473148728894911899636725620568,3464767863898496600635230229887755059872465980831855662820222561066841,1236237474771948237645946701200454775748410263541096295,297428959638095568348946280,193451598099274489729490793,6302376022870649356016080989059244270471990662349835902827,137753666422673856860522377429902136530600011210614,1225160094415779826884457197068861739442040,696982698705854903083654755735878830333817,1677063050133865967326420423569042050391930,3783299521304618261330163113870,15603927260779753506191225267913230080374598333140003327420083705610930490806062817219,3070244840157428127491186433988,253902993527745586656749948420782038981,3424327942089033556923159461193925452825427398109756434045759992897494,1047161832409672202259930230921310453396958867825741012871021200079264926389996156622325161949,3464767863898766295904814424849868367654688898680285242368260278493160,8578357880732024019750726999976514636615963767748933711450243265238993098523898372031895902560242,8578357880735362989321743486566406244883204995316166727437703603949033353662832838223211841396724,38633452652431808821139079434764359786380914273288519589415741297096351800251822831020884739585972220903841013759]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1708066733592506257648608023856128762475563074216066804029033456350001135227774365655113804925366628442933426536138244764524193597902247078632280203435697370175628585286424455479784987028606704075658405308010034739493448438778102177541236002033433919170338767126113118263831793128119428319224863513462453964247835195919039146224173808230196878502713557779382615698450300630781881193515138156029295744010129287551387005925523350420254390336613634873838851696081752197523138122896026562627252950212142319040486514819611109786042044904065138064047381168206783412184877623649359533262917516655057466483506117446556071474122908756025869391479939753632097351129185134451738176049056219523311032204854595488009425080299734480352641200872195288514588083718318266717087499991842389355212624570470690677764360067929626408617449610419729165031355021764876099589531095639570656185291693585173167214728869063488871047818320605107036314377025959120251420904018713984168714550067540976368111820900727442689379531934669939019682309061987252185231576436056257044177380265824845766198787892040519887818264924117296244735881783855662670072792764198494773585561460241265983479420664811118939795688794608515248125229713569902474080775623743203909002013298916125245790124274211809222832360855049023571516008525611164052415707111418023258289177495276824683733637214180134033623856515940583145894610065371055725953065089250820002591272836270598463904834498088571381188873145064479727637802980814612052828046540295962988394529715482791112001693318452587758305688531318229039818041658312558906644191845120319279533328835691222450232096680334531184526966662965494572555301233333353582353905339223253207743723660946383101617906729261251755760362518706564389087203479751112683617170330774213935210065756339951300145655121592262514670160928209063480204838283430854425320942116737811160969602927804273026618059520934570571660448654987300362132973376025097601453679792758490565364882309053059552986470954072185155590204060704611913959431524061029360088588457020687672667692843343028011298701483379797832726751542604345714117215153012951901033509168664321613342304349440732435467751653852353699759226094628167849717198965196827380901432083029593482983104571533144701447034109465294173482433665180738404327334614115177805853344632410342999788249225604412137714862089316875979807052807390957531457683733990574830041633692115433801482013331930486233210134465441163292411902609683544836510016229247963564168956637262031194057006371529482404774805920348262801278202394216900729040274846356713832576941357509867051106700798151015266703323326469021952142961956791191618181646774480152466093099912630024278635472964585396119095564095245458170966793609179104446820117745676862324378804104918627807257777771990112558633581505238972941478295550255030126436809468004390720149201950973008365614684808831992125123987664)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [307104350925728376260305018,4316031303732320324158857435616023886352878099536690028842,150907894869622587603185731867889738111368883314991,13871934742031161713619331778801004199894819142,2228535090779487476296339366215,28383378341058693888392054337353588073682877633615921351087709866588643717,3109858921414632362679431143821,28383378301559955648045267045372764384809882928406956677073404134754623924,1904776275956802030235892367815471968196530043026273465940472375479229110771524034,28383378309794107985924971190351142366780518056890495520944139309136388549,2357317122639863572147210756550,70273840964577914384837766770864611140390033106504566146013319188305665387717768081290047066055909887]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 15892748907063904825517601975626196773997568684375836865628290600383615072672665664911205464505728536843603596735538897463489442960173070937868327308782242855928328862986116868097464784758654324028888738977799105568892416496340049935865159081809104589239329989283217777358666972617900284617635209266983693514641481924832406309619377436469842394678561516152488866651043967128649133168253177960734256450516124762309521833288719911575143409963198328705873801079719080624983491663314862806945211106372052849086561598887680007505175300606301370702185848698815942424892883391521991507073748540212741035234081284608164470828593223536928446921434916083606967950741237331171448212122780470163637076633434721557620053775142496067861171779079784095659679277085967534834301065521144127714243597038140358718151207160715664392011738699677306586354158863684280205621547579936275724525200158027392691044563878826672008437256314434118108054258303815192725838955357648073629936882202110308972962991432940565064777428795835717359751543995274218316375771334882195340760143301910466437193484446699378046943160153017062843461731538113865997280029475049474837009791992553707852727326533371334799315501096100126488570304108329161516222554199310383008368948431854795279009991298172055382140199689350225853480472018150569346754246296444737923118516661786591062615786869476438919110141579976601807190907583957238842246215488577222430772568785902090029011313345866942791823928949903150227345149487977744880878396377162312691232082363640898831779470586170341530876226753095140537749656891840976774599576566846118963480383239626365299462808493500845180593089389329929629768518021935019388863614022717616687644997340845010624913351509651315390576907582905009672253421633249328537794988280136681425263547938121512349256480256562677789571723061313017499130548568690377961032039482077844046300199283150290617014363529409586184655740618741408453140088920133399416566778470143755053458443516842638273613825942150926204518931019733718166103741957374600876937896301351926439724220518905247696862920316382223092314207351581597470719614396887052231753671506498451790829704615537400638917506845934839186128620969026292534265722873340983590337277107334676629765655289273296985021201111137240744227959239605986583327214761652827714204510899028965796940118114795944878612486829080695638352349534274097958455079912422261551433954037893269541872424131958808761969103241824009351078133551785079571771635394835085958413386770099000924016160919334931412551641606135944659018345115603902842290211522444920510822436198702832488753241721153952155032151960189967983611821727744399396797979600363484470717227607065804522083917811100006799460305441180394963016060185415967793890506638518744727696375412097510691957181273010797360937862872126313943070412763846704353)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [10304702164991035156725125017772712,3464767859077143023443025673084509952653147860555784591352607397389114,139587679539010991618061380283449617961382667723581,10385851542738602978499239236576085,374784418923954293264589655,51629064394318847465813716079216602834653115075419047474406232,85075865770821159674155958126072832858,25962752021863695295038106232693595,299839283726515924628972381,299849023607386843272225631,379621450422038109479052131,307102578525087812459996005,35420883443539787686761,1822460533715320677875035841386,372367009952535204732904300,374785747035486605189784430,461828554846755158048351088,3464767862894552731640004291584413742225454634248960952345761810391923,10385851542738602906435041685709689,422945295101319433812482034193255823351379430260893127554393613180,2525695107773648283055474549629,2525695110135119790055116448638,3783299521305050719057461846912,696978714916476429529413804364936370365314,3464767862090936559993511375726302508610226583297864750810634583450501,3050435381382074904257051108230,2911778842689144690169569420167,3464767858876692612682616481531259598745772717789495399729457584317322,30911541116865416832086569659442059,3763488851832612035582506214285,3763488851832612105955277448079,10385792183276066169276841876661138,379621450331966117467988883,2387025266911683102404143883156,422945295886112814912510196464856175312228888187901728156615091093,383169560621908991149091840032848311675872798493057943,25962752096817538851017276697387928,3050424501787622185336264336282,2218597719509165467968665035675,32322569069099636368284,22433835080338885354398,249913038346299138246847882733287089055,35421784130494945862561,28383378326248952299538680918427958690770524390430975240968398567635854242,3179184780067605682460779094947,3464767863898888919487845310996011974010861700659448305525429768201124,307090476037699436669543334,290167877601823504884573095,23319422911065019687849,291385954105731089848116140,84416119580945347859700568580132840371,696982702843971547809843369277776825295800,10304702097283367658654853757707194,85080734143406172115689785660422923197,20852783324762019670245003187037128,28383378341062912836457873142254139006883945278511546332533568202578240474,93912721129927061847103061351351539492314344760295,46773717464511158394721261399979636542615818281969,275657519914511878966911986,3464767863898840002353195330697197176431845922246371265567871330067455]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 243368714166200089200033431833557436954520080552265013198856728599871187955893308927337467409734758630258672595843854194792077418352039359417268030727811831392981974921796090384548010712219739463578638677888242789419652977731231165602794706333106995689482017499592522971115018520588557599928783604497797526890161399858278498906949480099672330037754727454485118182785456570418409820599756949578477943912955858577765244059055989911584661218091087359859725663809568938182120234864381536779317294277569203875803056096322751256896768883821265946611958430155677854467113742337704738620291880003118896555399959828399793836852896201822566139518430039352156676734307263860034332370553248204771514788287428924759752725764159726878692908168399255357676390552925966247647803498145082597996896276971862058415480395822163219807281205593992752132868369482121740728602945593192576515038651995472589651966520300829446149590897488116813995930270078632500940037500091755172649047189528012698740469472163252497810198222874211679439306141871290749964133517431314656329529017688615824127425137963370906624601277878795035416704541454671050267242110143113737573131719096347226564251121133029251199842217589357306220188819367110532538198455567726289872985112159552306286747983425829941042228118824578596447074172611853305803551229306450445821723810911419644748714344413256874085040514896024083441568980961624408722172493367834767879512133294345885161547437976132840847468062197852739420563248351203762875000405043030626809207952971594342991109360661133607873000420076692032094621520801857024799312050359028810382145462152159765186457322364331119105697262228927370517242035346647755763739877403268635085715282138729971077748248659939596597178691264660333018437072032767341146951060175214550027315447551388646319516202779230541481603326773029124844626000647879981844447204420225451417218943500859956823021531301663618482497038042061396988644907351379505754897203566847367759244767761122020393124695770477338037324262415309970752096964415510824020685572245716799784109893076328550918363338137197400475299411629955961471799647176706274073919177541395003738328552191127947917861230887091314932427103114326102366202448084335202829661608135676788462750438220323045637026582752553037222896041902405375755517763500409845466347068552928863159046531043507053893815137381657630787938016718373545472892678110967916706475918815848149344343272043668181884209638021641909747508643533004988176302903057531059472508894674968865599658918318094531973868399578392109522219443995423518752014465565893419559962450194251326098594353361313724242803143594593062968763562492748696561082402006665998421305830343448273870665203215759775937465626387714571198297872073713724007704012559778397941998007795031453172334469550369506592818170604241563948963579720522984885177080494293577039361424248911630824034718525664181447259984961475126662215941402753293860165730361372919793838566865849250536783772939350067439065542133022211700001013497483738001840166545294050711503546233438124726576676130581481169813750138999123776249401389979541090190310520967986710281)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [85078462147038648756967722251363066889,473913974660849086315439114,25962752060549764262578407898850327,6302376030178737438248404532298178291808774238537826346028,2297839181240535336186712073261,28383378341056484152403808235626793487457590343803540372603191998706263089,275660766541468859902043190,5709682299035464655925693369731698959655412805,280497946928776278099272774,696982703574168036743981425095202143478881,769333011496362536514702258105210972760180117151327357,74445774203719413442108641271005521022,2981114375553048459934852588672,10304702097283367658654854294578305,1693330138695022187753662765638481763607692,84416119580945347859700568581206746253,2525699947904541684425098732686,94229996687,5709671416650406860326762782375785192223581334,252563705030938622597745653181502366871,138856393502459446195988543007836795096748495119512,18599518476948642483338686373345572243207267482,10304702164991035156725125017740443,20852812838262002651514132259775663,30830500685095895032000235791361200,85080896392756504340539633194451150013,3763488853161210035821708485822,85080895838114635599865763428180501696,5709671415981249186735233671861145115716166849,3050387024349290323488914842818,422945295223937035282720405695368027358751194186702656356177847491,422945294439251422758432902705630535953183296953499310896674940100,28383378341062913228824627935580278763502786572197472944114878345020089543,229721881895328937474761928,291385953727318742602654922,7871666430898299581167719367034448932436919459878903129293,203120790380200595991831758,85078462147038647871397899326131709135,3723878398533872686337485448401,1916655063575693999298098441904903649043667,3644650234838854561046080103643,10304583310648117730904779124876509,139579116047406914187329197901857014482057622168798,383170292933779820497694561782765244140753908999136488,3109815400085126236027799643370,345601031588380344206989323842232094762229119962010336224521174946319180178669,45749042318667342390511,3783299521305122741461758977265,340167645512758255807133971145242789119904202351151538524931164610359659209970,191031531319292801675961587,270822702007711306288637172,1109328481019049873395005072632,28042221911050895467770,51629063999174105662049642947658832315063073408809445168915707,6302375976461325975479482805951083545000539101091793609980,143603999822854964576087102780929002626400966026493,142142498185524061657883417948212719606745033483518,146527003097516770412494472446361568665712831112447,147988504734847673330698157279077851685368763655424,51629064077010396405658747162220984408315827330192154172794113,149084630962873102208511111308914418714969807693058,144700126050880393453900056810765569656002010064131,146527003097544022101654662851660923430571925742852,143603999822882216265247293186228357391260060656901,149450006372178576248901842111794134705024696198406,145065501460185867494290787613645285646056898569479,1185383432608828524039689022725090998320497893527430408,6302375983405019837632276278887026595211758492284134565129,7871666430893304176103041197273542866922284270220122203402,7871666430893304197881112680183889131341799673204773692683,5621571825393827266339714830750809503633296250454409863611583450785036,6302375984866655470001136081906710231629635508872398710029,1221301296847959914420304098117906450653401079023052046,82162260420099270500853586746922648750486038645052044220769551,51629064074017241052415947020588852169831607497059124287579408,51629064068026545305697023426075937695832657180874727363912977,51629064011148188576723508627984562211169236163726133659051282,149450006372202502839643417587059314043483299456275,82162260420099270501049592713420258117915395483037363184280853,5621571825393140624531614649293407402201019568641314048527907508331798,769333005786745585648471205641826343955758980301792535,6302375985963004514884532713444554438431165013240762803480,4179214678701243448553802856765440138158436572739245535085280310207770,6302375980116552103128043960726961342128441359869292750107,769333006098999574570865799838293398905090623368537373,769333005385321291015438969313010069397348899907085598,51629064011152573616907839921542823646036393421468176945980703,17663589605821739614048919345789425542442689824,149212574850063778728197518049700731335832093168846883373092949119846523378172509607306529,2786653352040515638155064400490262922900332086279845519253682053507270544418088229,422945292845261483965095374914220869059880970442017625511150429478,422945292918869151642185107216508179951638354700465272683694859559,268409573870058940658459945,422945292894307323198826964248271742749670647133181988332311356715,56377825827973983315244,422945295518092364201698092666216165009276399867385600698999121197,308312981921908126154990894,33102090922442304257551995165156655,3464772801014132821685674336689650020405015657712298602444013532259633,1916702915783829464412121803398435084117299,422945292379325963378236110884008349593820969336406193777420674356,28558900489821458171881489800275254,25962752079892577376419072032875832,25069929847608789446143348895851833,25962752096824622490822376517248315,149450006372178576248901842114302891905649486275901,3464767860484145671238194871202983597116725634676754441244439491814718,3464767863296287266651090366712511884790802719923465599219226893002047,32765309057824266593601,33059159596418252842307,85080896343200215667049097790971880773,422945295886103832155395346189623504362884656767932466887016752457,3464767863899232342163744827985148108475491018439390152993597087982923,34015270764847797478564329853048717884536908568210700802550101642662815054,85077488393296385825606217219619857743,85080896194647411690709293932947187024,3464767863898962434376111199446542801721415933247868570418132877747540,1822460534305670535827316450645,643803781651498107510304056662,31732093114755835897175,2386991416988733892787251750233,101951203158924231407282085048514936566206888551770,51629063951275946278873746558277280443940861621356021124572507,4179214678701096281086643619186306997329076728214268056959722356614496,85080409377196797426483078911920743777,1822439979614915722181572044131,51629063993180121224425395029824727396604220412840122196829542,769333742380441192789029803905842110869934754031904104,222464932326323257011381609,4040782583748739252703300101483,213351479115639299944514897552012354929,17708191096214095153111668409868809283771245939,2525695107773648283055470388599,1682441102953482770619957652218176937108866,3549170796561999235,28383378339413189331070848295198618891123498887672820318411735279185339782,960849642111882404584377391150185955518780958546699658,3070215825937757376390993782156,21371685052776314278767297338068393698424694931458991959387575458840531928715389773202,274490611761449387114373338842778412438,31879288760580645823896,28383378301559955648045266313908305536786885258920192927523884510319486361,3464767859077143023443025673084509953221055329458031363223131507303835,22433835009961551111580,34236126647918778476174189657240040873820617283889741819738843010287412637,296219591114641966700995999,85080734143412214383964900943617303969,37635321559668350363042,3464767861287614732278709824132379258873173829272805198672496350373283,28383378247256296534835314254334769443320754959992911044600425039195284901,939963322123550787850383238522787528317058650599237045,45939749326537067706881581883527125617629666189423958963029536263687579095,769333011094388305695423385411091613657454196655302115,159159039578391596973274469968706510113716741296784264343329817964413280175012726035981797,422945295861604844628331570355237381000042764625663240612780877311]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 5509908821213204607563230096672701571896804583480762368042227501892771140595202075994724857251651577834144820384914917428670675564751328501764394283529292665900490596515982474893442312119155882855799379439232282561681263898622579828551285724816550629827266491340395051793549390424879632329118954599472044007493300325753183353378206702758914150608069290146802435036616163096998968588818828615632832827811807489519723370319092061985937318522351867251606487263034461577187509172900932495251410276705150470515813044621283213929502954486152443825752572133803986702218169669933318473395145297832675663543379661668726565103872209918945120278304861862585509439612613117543045520894231828141840105944035029174709338690639531716948959462795225839303814538009863187409528745807211766669566865924211805173232843249584983889706089677133251787769976973455757400354378545796905743922443962070738880686873116069313845986744077065273146534715684319150670334462420704727706939149028771070405066388968752638697062096419216293966008644322430234408947314032547282502866102389710313744719272841533612078186622797732347990419296327165606193607758922374550997961585996634192843337226055428734302650750219947928524095047972285162000924123086383229824621558870400554990392758971985483527540564747845295730037357941677598481694194853106997778465360599352763397245262716329933892982037963236796870307237960722857132672182218978903857210825643363667020042774305349866273927320193407158072148945442832683580463083847384223561076511442283529151741458483082364357688682829849284487804771273527246466361065388705066767018105944047205900868532561061577878353929755363852084156045698252663685811181228397814688549551167000182539132284153160198144660701287113573939929469243003174475288902104758022266168027512464491970309263608960415669612420616600094456346261841578470247297758137823798389774132372009635249754498572941796842016867105222080917369196736179158993403724930108651044102248465560187546869842186226512941990046666092811096273841790158608656872865725857323568959198859557631909288607769643521539174152618074290371906541361551286993349171627726332023139473896741266965944023665596013346148059548593988824200562957476137174154100237983959816268068419381777337650107331481900264534073106019607332467632901719291011520966545415965492423263999123439990444759694834667765830137516328570369898533930734900310100472119349592382539480307089967672838626964888061121536049513583512405658156904629338736614438708867968115573539901303007653266938850381414906647660553049275523287410881477994345152273070190610224991561145720483070238841620022273511380898619474569706146366673377487331098600358576925855025933486657661357963616324440868015634627179363430884319890235087699343190875997167322257033774716035388544511970621971796569846762054424251922878937700937569579634814014117802275497224554062404550362004467819531327117936127748512235546779579622883395036523965971407491536292004598171429039316012763863320150797326979028574701534379509543652985700289209910260631441320949554702559549459074838288462325769695898017481657380222256584865600714690941059494214911693412051895021938266574166958491971996381293880248205322904860340266613050635775108298066119837912912852678895391416699853286374805964140878218896404363569552064847026053911517572474522848247061592722034279709548201969848087668977579384023216876437563248125)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [11463971551604790058553810532699351082895123972,5709671415981249166923357192406609818551264773,25962752079892577376412467714369033,232516634385822613102088132820073317584510846817431226057151015392228774454827,302264663042668083249227308,93912721080890513801960639842622276000015499306541,28383378326242524007863356946232843248562582917962913453951450052377191985,422945294488315232617189202522260062630968353331071317560152466994,696978714185953157066639443543866603251258,3464767863697089900687622715267650966105749382441951156083412744185413,85080734143412216745436372754591622728,3763492480381300654490329720393,138856928720344210443661032259848856469732942784081,2052668318001184734998562443533142901827160,769333005965195103379682060990288310344813250986845791,159159039578384359967697137706492536927147486608330789709491255570945641458246430005044833,1208826539343171935518875293334841816458851,3464767857269141540273168154755067832509159964849345471400315991271012,3464767850841193188840372575498240083509218420657983477923213631989350,696981374102753636903678039636835883296361,301057360662522765765617258,10385831759876343176705040727320173,631603954388920033909855359428586725713518,28558900509164714169720502517016184,2297839180797813474023931684473,10385831787687244820025515302495868,16414736981689524947233096101202041478446589572,229721734285345357396649606,232516635369987386375832964968093832324388388404032282299301903180865777608328,1284139652481625723018846600955067855240252607295006350,3464767863897491238658706957009990485819206345954183946462052192528015,769333005965151547236716180866964998395059785632523920,422945292379340932078005653991696591733877649507093503241456068241,769333006099021365270014699856655847466100343849100994,3763492480380868238555748083402,2816296126886899830450861189644080680364472970364068234127468069322686022323218259,24988928965839486696641691890001794,15603927260779643078249676618843585284316497887811796293158860950363093077749232740278,1221301296847959921066768783763030213277021321112233930,28383418785918222374055143125199962851770202186130846700240832458241517520,696981374102753636903678039636835883821009,85080733578840224238141605506566137812,308312833789489383155115989,3179184781838457049551477843926,46773672863008129773232949350451117808849588758514,15603927260781409925314455003173168581817285407818020027322555398893249928677615904766,20852842774920114152790066930427903]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 643761787707433608454283123088496962100346298684786385904991752823926626471363971738751938402654327478595447982607076414088600158040041874197997689071968616383473446430962635616085533365351895630260011891385503751337333946497435991491192510629880585336253207640232404380528769095190473024754072143862861106517449858676915589246179065935002414066904625191201758267971078251112798437975343476182828927267826101116895128456902746679102778819896704599970598074807762658710874148171716158923787515530680500313339907184397125785325942732097070679989448523736209927847710246384710819078202057491308128352211692053469654600227370365110691188290710462127306621922567403118713273232525538258891919261949604067772175569270647457457713290905415196959154371587934902802986281033865176642223660089747203448343606106261058168259464098563972521895720196411518627682241216650962396524905150483825681317363855266207389267939933526031506016242095190621959849375123394690969409929684987593868523065000629410502367472411442392664462584784643817391392398555155792694276358221999962889647429000722953659679999440046048743314347444791194712565929791219703018899980371820941962341083692118865648118475871898836547253863174383929006176021604892061056367557785778994596980127710641153472350618464399946848916661012823960951651735104979537064840485619184519286057457589221106321185421503815712615103764976102608895059864845541212458037315566223189673472935755501463600408580684596846457599497343184949574561007977947557256930574157358766031075293863290836652864546166277507681581517376932659527480850322717854216763919640796192560115175518345939575542170791588207708192335802026562646924087956195312434266828931275445991062320854230366988103564876434291843296197191018856684195547284249668274114503793677435097493721467026921286229627343743483134927475840385137083970712085854906955479474991658847171782058331029546924685469124231769829420382574040602322086372641094204815478067964945300322798045208674802735000907717719509059210697337382704359767145383565232902732887962386462097671166047970163906716949351445764733381016851498229417256100638019064826037631174283516081650817931974974464725668642324551950206339719731530421343749743024976019147847603763254906825510893421180533769081833025750595151147261019034205402139500324152455422265896500850943281749209253440281289830361148158212556185971284173262167840519507073558475804382758060744327238145514903259739538524663278735852837210174026495300357748608089860354722796811247484325042313147023059367467607438444853556317830371813764934513508137230087300656217456901463482355165725090079511892764846387001965323314996471529016984733901977827908622639756472491895834966881220059239502979497214823902268695741326663261679322689762950725690268333056992532135541504735335572366896882034631359295498668450905738701549910407086239049606786473172927526794914310794046419714737897085854421541629828537560729743872179816416457678169682548477642404675946779486170477393879478450570672309380222311180057865342)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [85080733895756500629881883407323932714,1822452069758609631605758142541,3464772801015408004645403213525386089898301746402064264273661107546190,3763488853161210035821440051279,85080734133499023252970383310095788113,769333008150836944130428097352839479597592088935147605,37193103907133142902871,3763492480381408787072150284376,3763492480381246578311063054426,85080734133499023252970383310096312415,3464767852046053416093236088281939817149700236755545170889324962424932,304671740017608549830666341,13827725273538252973794968149973404872833837158,28383378341062511445264720933612037858061468239275786160645253161062148230,51629064439226772090437544858920933407462062613034673854392455,2248670961509874850176664857702510758209680,51629064011150381587481078941028971626380119809086557445335193,20852832871399801869550632661985434,1176142151667820928767489943151653846984859,30830530399284500387288126004832415,422945295567341769059572452703688820547711062884392289761596713120,28383378316375522877707638860680378007473049417937407068251275775982872738,304670559426093387682982061,51629064439222755637095094744185833572659466771840415852046512,769333008150706277031651354166575173376370134888655070,85080896343200216404954926918962817248,3464767863897564810419117032760399554458426501465228127117319831726404,28558900523671824005078462306888097,3464767862091230763221686531921207598601925481732709509594370574035412,15603927252639336939049465416346417945364832334031886502158961168880171045607682517484,3464767839591425270793139723821179433291948325290091250674245161921023]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 504376658552512387887503185616217956947370387545882609179742683172780907324466538900239602492390527923577234465677521633264797150881194136509015269971012015776041408791653735492034646355437580878076150958766719198613725033783403920165977472815143308406005660520202979685550238246783375102820094165071262960483980763463851674447163008095717136565935854889078886514789352082009929444369049761649338192164003179971727699975543434527144027336114940116168464136989071858900557975726959481845324299717699787470074598991577342720757178378225962976317950074633432357838261269827286298083144840884232980008019475991707611260164181430457816633462253606978250682053070050102866638877158176471079142305238351203178691402569771872730872755307343245723562115461035136491964282635662439285382583458794039367636995997885662187009564304582731187427493616152822309281964006171811980543212819644624996519682022701225757698574816981915243319097573276460339217836904815623276271501953595128227553982794209007570286869074038249425721108573498534986593321108813145914941150597814908734257813976903895643188666308774978340530336649780984483929113576857184553468419338107280145416223760779591613154320326856093875976052755621412224445350644629863044620851872302842987550909767466116724393149712031593176662945129745734031137075198353067750209149354658690865252269075696768864369715807363244873086767420118407628565243125578181291513007149840007676681989714210815446745940403172188567127470076782267483259017308555475370835647414201485768394091296192626424556175512700565624433808010506146786589112004227996999975015335190745834366330302191149943923530336637772608078844109784580410932027271358224305982327283643146448760984702966050059330681848666460484686064031810685803997421719724485550858118665055743210449284069994444473904469058858907610449551923946894585747878667576789692779915502372484864712267128594737137606385606601245516189903219972025671714060874495372601165984180801604365231564779086637942765285187995494505909664042485321389858751143406836677026590304244727268537176094780486816664334167386197698839469831673536605639213405357246757250866661519567189368706012147845796164145225669773131943153366914648988552909718286655919839480773615697807919925891390378470568867399033403824369307426141058009250272494730057199969748036211644797890901605693312179005403332394360036755331453222457557640992154776790352072900242748790892496236188198885495376297475586642975975731067250419987755932708268746741463406274211957879184206550470458645377054922333126260314036863254613051661733452169091051248677678289900587811105728956975426173911258178228347063634491754124175634370026261000976617556521015114697712518745538921567048095570799911798039369004976424691307337713343402796168586242576307707293951794959135972403785430624091103884094691570966022841366438908642361376877969644293791270899896447383823715305)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [422945292918875155126115688943015067540521035802013092121978022406,422945292918875155126115688943015067540521035801995053534212729510,422945295665433442776084781728663036938653577331967611573887740599,30992789678531565876379096182631096,3464767860082288464729108760065851940436873358642220529213668393396922,3464767860081994225584166249356242221981070162820067546279982861822652,37486918606071883737790,3119749143987603480730615818943,3783299521305122723869572934338,139218781199998666204364634943507388860629688003273,23193396554296681299742522787161734875863092478190349499461086860941706660852299377362,287123632921345231827787419304745282260,3486222926243858164775181658853,3763492480381156550302202997483,270824916932271175287974636,81850871814052290831624681433315358944043824065265,28383378316374719752048319600188251091687655647470673367491313144158923510,232516633738714774064899030348806070265900124379267910408221997923292620434167,3464767839591425270809218739531617148600737605437962680920225715497731,41525058277024065862593063625176192683804336874404879629196366943013251845,307100217017585012958997254,33832267591039696055123716804782855,459410260377588336681724682,18422593422227070910214305196627728539778099979,16530282385046878006032,4179298600441068176644767474431780383458885790614260713998449434864428,1236260128716436345514581441159290972972379443826338608,1715106215930280768305070483389440180628282,279557723802600560970532797119911420127351942507417098327751354241636182698819,1125473186451626883978036085197965059662990455236406088,696981373615817306568941990845324203043697,6302382017580485042902420160369077013959421219063513131899,575683305181814113563306107204276082191357110413956750796698737776496343444514694886073350732996455639934,3464767863698168807480676807463169690943206926498683899883553725262808,3464767839591376221972078704062176691191097472538837821667037298240473,422945295420168314492520644063770858134316939495646007644100930523,51629064077011127334965033328705990372913597619661715868134365,1257898205234696014747354835934,85080734143368688331569858472133438433,15603927259871483552150561723841281564561615100107175097833922734480058056994196466675,769333006099021365270014699857865068541743927097469945,232516635369984092955036061226039657111067377592742700256739329971260603935738,83767947932985831295545620184403789621232443106370551889996795,10142165515839987366164029436734460,422945295567222025671281398040982303821240898878604346062653008893,36749967916137334844414,36750166096499361033215]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 8047411977135705525272493721709079317887872968240176598045874714617773924858347391917756831259746543498795968509905834543468629509580010739305858846582683324464377082464978813255514953213121969538785264883027645629177959515451071864630904521852461643345808702090968253821412783393558907565865701657545554409661115864691475370126886471856699838812181434631748390271097282381679295496504398376266870317864124889638845920149050640677446801785409366505817427488170426270201107534487092477058370047742902367448038759174871727520355704313610044632037563294243684587879884536803085180805766397912222904205659895540229036031851887922812371743127870372244771586398294931364999231992772856188756909233974666596276377439488950512317476407486952622941678744400514300098553037388650479595671085148222413367169800314279592314429014350849279204043534219998995532284167868607185858108444443805499138777419666361694082641631491639439082165401138735104735454053521613244680187491066678759107996420837717875770357953309635524385308990683851797690520298580747576049570475447179006117083498534124282177874024998660040772814847617687968343923259550097991103616111298181772889661810979083753067532947994236188207664763145614407036728007685283775238844339392775188398985303883621485822105698283444874948328759163993076014166702801701712649806639053437955356412078745473276677564096784446224037672842751285166855208814093283221603172703620797086581951115352109083507650223129193617369998255600739506602572140328863206099050416059438725763186642260081416927938673369681762688762925441858474900910532114472220976107118545527517948938175270224339949179398305172105088773406250980762628329959182284217206440140526409685148122040658180022913852237672685097429489371663148604718618352245894822279408786183312865378153209091756871010726493020004757014944857043574832288433251054474757188437280278436387726655176958297240698350313428938837857866562842973478845627194832625611993135724721267670884859315018089572814607449639681244295453408683856274794387939332628468129980723737358290002306003836178332234858351797567591918819061749994625293377159388104964213000628205050272300177472019221298451983683758702859960373040313850572259838379316819955944843210822734317797751640084264979823749016860948997883055811844215689035485982295838374028186752886841664175409516303050194842331673383235072998498533529245914011970273447557842032778735771019764988025828428786860234576033772576776678560473544132555630298982199226119956211263000027902254115433240084418418862882335895740513622244960683940415629373162210491473640151631785134412352619945846201456097211821184685708730888141976358263404892216386228486537253130574197876935979454408552036323564977100300849850979462822036719300364006932113161434572301452916431481218990310834625661542941141723591092558257732096163874075394354804097045629771235488908517012291800577960464047946473041776727465973024993172523038470223401181777089461545521796964110604390022910327609544257590899752730386)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [276877220524476501689412608,308307963849053923833490433,308310325320560923475389442,459410260233429169751370755,425564321925098646422989828,51629064382344764952700273933565768595121080245662583836552197,422945295689959374184144638912880049383789577513816320651593427974,422945295763495206499023961375050505632769964501811251736438811655,1267796893239991584389442710536,1257898213499882221279385463817,3169280050826692272139925957642,3169263123504034425896656481291,422945295886136760518035257322405774960303670444770431338663554060,51629064439221659198656658470413025351505676383929809524141069,422945295420165310740254669110869411862840187092802339698818067470,422945295885924223469080439088133604225893920385541158080418327567,1267801728500530172937626364944,10385802025136883935279261779667985,10142205125085246017967721440160786,10385851615280202633383372511423507,10304702149267915897954249730960404,10385831768339709429784969992776726,3464767858474492157118181324412186756029529277601894875507490043112471,10142413171556249846133802480872472,3464767863898496576689622028438019887931476582617581199413106298498073,10385851542738455350496855082740762,26043881727983312981501561618967579,10142413177600879592720896381070364,8276074915343749669611879468182557,10142413177600879592720896649571358,10142413177598518121249085675252767,93912720454735730393027595335580943516501423631392,3464767863899036173771490853748020638956980146996971020010147392957473,10142403264407387126731452154260514,10142165521884764038231549381880867,10385831735697826784416854743264292,35049241881443711800614141754649637,85080895838114635157125884663571360806,84416120086063570990229074940846418983,206705258046713362281417404018794933288,83086648671663730686843616574586760233,83086648671663730686843616574586235946,85080734083956028926662957475138907179,691528878591938620259518656872487829777452,696982702518977619131554366400334152903725,510158041833647881903540387788750016855137587894018428516687817774,18421373885451976025779508284618478049950411823,51629064077010394487571424220683999335317958256848651952532528,5068976840457039289867317337057640708472209091113729297826720308735025,150910660243705608583322929829015011349167412587570,42187625926315959986204751445584972505154921870362589871157369988564364339,2831225165319419102325967008033439064433382269782293552607080268925257575381773364,153551436710386915750325335,6302385010741235643191408464176367211030010457872063704154,6302376030178559048660247388983344182944992349645911796828,1257898211580556124493024373854,93912721124490525185567782559398937248384177450080,1257893374253964196285978586210,4090226434055945436083524840548,422945295518259998441462499937308052156730627192599124148927507558,1238057313207405113260661681255,10385792179651207171816620146732139,10385792168765562006875540051242093,10142353727457689917378763070286959,1904776270655789008858276787191201863236707203839579748046218524736311441004342385,691536855745240747478556471756207105453171,6302375985597807511513395147719416540449032888392767188087,41966770043218661920480924294011214286640522665785918482176827630576348282,10304702135969731828150133280648326,64484691401877947989042075076309838390966007180977037866380439,302264220266747311642553556,12668184549795154701110051663581152524852669653,20203577850363389209749064449305827,422945295567222025671281398040982303940083142650000852452968934628,2416720116099134412842527730917,297428516934256595875507430,10304702158944044875403946177244393,5620468419236390715034703530061179859747384554,3763488853160777663870545046763,232516635369984094762841361017403717095774731476550628094217697976902543650028,85080734004689179900673186410368117999,3464767863697089900687622626064670174579999464039494111842686418726224,10884026937243897532069148304969246812118625625,87700268294428788073989713012633575846185589288283,2268149173217337386396398955868,9991561500738804894483846090999055464344235357,307089591692840209402735966,11463966107086838174090522031710536336195497351,297428074212398826846367113,28383405305945088587083985111295490808960251307342937576512948983433178581,28383405305935245846357623388579765608216887418375224546751125421223226878,46773628245196810254375456937831156256319115800063]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 16452661720881216831693087682898324041877857591700334633218020680393393783731372750264831183642624204107404076103936570751150136018779422055886158760273341962894511388186448935715595110839033183186518046440097221549578132606815005128820456562863632278879304879426992220047210862620155988694074278079818248752979801390055224524767865665149667224968495707281730242180485673068262422168857353076166281200661809499896787402503433437852652566500762490734457972821428478552763558245944175762735967415655965980267633577661163221568468216226461300074021026604766734806881558134142095364977791623878239832084022068633105615748541417425737061023196129014439042562956400956322383578258338746801970974410157985161981725455992622120869617895007371423318428807527021494909150746178691196209673279100519514114901606780829551331446311955136291209681586219763186737842250130007653479738491753930957252446922028969266347159208794906571996064605597379155077479454793631818877703830543460004018586540116429580391292238341954875441489945708779874081255108065133721998982971061388097107680592226763664802705864901306857640044776490369537093509091471920051786121356350995192108173648043401504880902578479395946059131691085028491785133567799600098373413594186141410728861884473093980338990201019207526027223953995243419701973824218027943467725864874165788127597651100528118883775383445829975902054666418392974898276579872969207024184202245504234263560230743729421808321162848901492106735760522630325775364510429606201603362305695352177948294457500848267952419430754692901389180881429989863778743171336241981874788064782353541027606867099098073837975607374964741787581594574298014575458653724529585075055515721907142365128572140663480539414277985963910468305651955626625413809787200304334668633939925473350910560477231859374530056664221556232629037706685854380882923680705771033798179067036634498765973524735118661094371624589434513862041217424470873312986327967063870165701805238304339928347968160556514806705297680817234209237484609497695766168779125641609615224881490225498598888639295815952302168481614964627276281336155463754942448827047066731789489500040244361963358810209283776577735228169749485187261252829416422286624248939834599916114505791228821356774641785602540031040752468722254369419804979393596853897266977403193165862847511952119310995230490498762970767986932103076477221905490886154730927399702053610002806045418542749054266519880422398426089921040960894009222071724935885928249739121645146476224347866036622100483716840337962115937315607858829184972574712610908989932348823839027368039341683634212425533929780644667279718180774224162846223070960290414594983281908386527343989203708491651104928142243199438796904056007398692008470750263202776446824913253174182415045549294724111978351509546160575091507081747929943345788828858868123645342984570025672303116989341486648778558385053833370108473570978611431767678499879169999799548616146732946828398326338858458660602550148744777960730844511545737231343268538298836664188929486914724733584962882779326073314412757484553683033144189076640080787215632979340799381474672067677965068886371036488647113659202107035838352756139524944868090471972513571747986698554)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [3464771155509673565229202073801240918971778038881632926982097431604753,297428516988302005459693074,1904776273968977749434563981137661100687191275685808533882938945353800319675313684,1904776275956963789915895271657234221365104099042980415608049839983818462330793498,81121816020803975778069534929643003122013058084444,3464767862291019111961006134992677927301669494941872543371030585847449,159519692437315260803856640226820337382,11463971551604627779462686693076286362866396927,2525669720921750189604904677120,3050464403865959071168912338783,28383378339406560466433004552944801858356730037442971082340551579556294528,28383378247256296534829331232363834227198554655978854448594636812263010195,100622111701973356930063404942042017328637945187650110592693680330488253567113966407716089667309711259,28383378247256296534829329770639173108098262024262586561796362695835824106,4716004358291551501044811190684813838357280468202078330327430027856253848799962918474827021176753851644948479]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 14093290202772856166929669235658080585367762476634632766744149037797989543648091869295494934376131254906319426506894803062135055552535608239761815902323039431526811245202985268080686187208668544073616645857813356026896841212821076999407364716154503103669595429737987496017500702162971127707586068934041707495849234641004992510690303746171602302287913267383260201634594492354814675843895522484155899299992767150875652446282997328870935418758404363280297976264414065027308066010650612869535458226898958582613020896942789278293607788029791768845271487336317679292491435506060399294577679420297726721667964750142946162693780909976192671827140181555516236908055926399168625571399854314265603788256160082421269291585420189130295466621056102166560477039399013129385119940798834391186103163857067380504565531858934802995811922794417827577278242573681645448674655121630248332052365948825366355002669049515365168835278426094762437327015451115831415716696360800761092164855959685856261066434177091989727591408850513885326027889720344861152555779531928601430847355304285701590502641916453932936843850819695741853018295733665866864324801487636783739220311023533703808563948823008465612805884154653925512587192792545912652880311441745415694201209954061327270978465419438907813698517951850605517248862141359490412564347637227200291569144709013309154940516805393333551314234452928418291451265873240834292576516837386559426102107417715379059838812831276918012849929109167517937057891478028886589767613290559153223526196204506841554002854509548277818546994715986684827972570029031306841741957374666115137644582017529141090538311542396146058864640271672318967930100044526137695557080146613165219869037307724730343324949003724211009513072485237060198204093356928813137861725035014269329425189512377150331657360211805984846451476248666496855519410903999709713431928998226267418626285421640100967147697813652942421390725730927116803297384959027701708161745190331357069502585568135171618911694352620588628634086163759837533795530788414398396240288923908093053078967738935349955437770727356861112334023140910351459989601009939199015474588665283133676233388171389444300357311729889105391936466026849064912983613228108879245567625130518562771357811004107071656023848944397091209408032531737228172045804252658531380998077057703590136112148867419127346721688130654745525445305762413910783719971525517345489391738051392617566106534191247898458166560788678545261425098475533575631086046826690716032695094784329867579883295749851215401212802896696643367040156669107789307056610776548379896054500927640847178442234706220077666674928212556614894932830168577940314355576883225164791574166018343462263777705264052443456611708111304607904042680865941909210452405813554764500558732384942559943734770485459052339324718963625079197833172447417294109821933295057389268343477392482359172653170930543616627520331949)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [308312391463996776758849547,2436538038388404773580211793933,2060145019782139935793348882447,1267801731894731082500184092691,24990305660349459235661757578915867,307103758792315214134685725,286548627387671304760995873,85080734004733911041550745019358294052,422945295518218089151172161664493399153453211221938305167971495974,10385831787687245000189298854506535,2786653352040515631572041442525099476797535667486009445048437145529160465666682922,137394891865125884497274740730019851660523482165292,93912721129927066390402426650582846625297552289972,10705185347091947133866422845811307700389163189,2357267556681259363555492343990,769333005786745585648471205641826343955761179325051063,36749859820935689580769,232516966694242077287260927038867300558419002795615071767099196108623414472962,22717259503954093552173531802120524,64313610587428160441631992109484804148870368604501,51629064077008932985934093317846955000670012562216795399991638,3464767852448278385600013947062335823880951761665915580153925005488473,6302376009349751958505809300265593555576118555550491259226,46605715477240123494024735054438209554256322803264019284111711,10385851604394557576544077440921952,168830454725803101340374023214653419874,3723878398533872721526152507748,308310325320560923475489125,232516635369987385170531352048274045114809128854353603808666996816566255792488,3464767863899158797365483582086091941315223142730446803049465322058099,299838987155334721877455221,336095397918854265183121783,149212574850080967058303734657349544949530009916632234798692524112204830894483735809503611,2971186666981141018193452118396,2367221859996695764190116360574,251482546468226288100487552,166173459780896683451999504693614686593,70455412472758985807693058785398698370,2069085621009077348776968584234575009329540,6179767406347280362331983491746718714275111403454825542027,2139420334092844190245998309772,147561671156641343425593460808686711183,2297893584083135722607916265873,1208826541371472343602591231437376753709458,167502768866715606147261295601824969107,422945295763492213342912259128543824547854284848665931132630380949,28383378308146393005979687392527409836310580244148823059931594731734086039,232516635369977510334597376556985649833027427387192937344919935453241843560861,15603927260781852284201649057366217671982194917472956958446611371770809404026384200098,127827372120321315077568191391960748905256513821247019155853500020042206508754133333225935,1047161832409672213115438664326153866729589141659856098560206123765731566212408323008587805182,1047161832409672213119524565568257463823882505104288240246988798953259390243931715950303162879]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 139209812902645273330050465839947487536673341595745217367198194906272420360083544883975095954874233388837146222642585216584332516172964035183623747394364070288543482509982205620379574201735139115881557757972742450408243746272214714331580729542589151299455140193315136123859045265843136242428426622259336751025894868436896599523875288733460376409443190565024431433127299751134483450048743057313541087516615724316694468859061134213768554687740292170200999220861035349986363870041750175287153668161823119708831187231291511778543868560048028495098035783625011350627730949834340908871553836937175322053082931620082053901159398023335268207738795402811899294396345456755974828537395450377891650999582421447943387334837549190459269745594264509724793040425182134567050194895608365765643948834827584498450724111287549249463544309344775090785904473122007608606466236240134766342945841885157190883692575190948887014523126658314922695325014859817569574926808964403905767072950753428380103507738944188188225026815661648493594609275857128506990117556373814440247964103962584573989771987988462351593160721115619892367352325977810568120952625189170114198387377974670197911930729220192749631056547613105413790185640372485481761894816118457891354149654102281000747673299826334531933011172079747747054089317290454683416689647031196990809902135926573367477119375394129319797709421708660648006729620865102656362422510143432796715363607745406672608349261289790255610180301015938601117170704098635049393089480141225271206359524161135362558022457036956447809915289986031686408083043807312902055285863243051766394079276642648504576756177605982559897387398729771845423910200600321704654661289436168580987525993296957407839343883282843063779803941036119519575958018120734915892145515216504395356190686500365180753796680778960333558512243047178265557224543057897631369827577459717628185179215568229326152812492469371547506010092404677420581703569857395386025176977728088093913079069423467630948505700634207947973949399773636717659385853222036949091242545975279051485204450770944587393284756420932632393902692477955113193940039567921211995753197385241311966971414365541565624576063067773427571465883946619113214113781066104436445232926638620851710926066066915439741139906700838924500597269082282442736401897596371709647302694181479000208188050006451762245809174119104729432046230796748870141009282770994576073896782876991238154651748475674849807144693387688119457438539504308601856421173456857781607241070586027122446174690920669169088241595977054259442790222880996452298588802112962468281809346575101017726887068280940571986183151476673056119923705087891544302649279376807852312829848338788968436886478224404386889737134513800162050362503764984781266615649005062357366623435200906797373660077418981445970063421994468676234947557786416400237799424234304816920512260362116087009548068251003433462021593660825860097726361527054350221562490158111511314002927259544206471384747072126775209039089266419208791171765523224558231952047898487194683810252152704081320)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [15603927260781410531929711465927271049165340844229878413125100471548004074026286625307,28383378342697569777255801244653701213606663691950858747318999365043794460,3464771155511071225109175512260308300992754790493158866296077475033643,307098446130153936842043950,252573928226992393530623672071119352368,210374344090879685070074417,28383378301564777271365623704504562661915436468488317954890372601955136052,3464767860483753256584875894366534785438996648271248469792971828408885,3464767860483753256584875894350201231826791602025006488636246954258998,232516635369974219928427755795010555381385659770733157266028594349533117198904,232516635369987386375734750545044733566215395617268155207332694846203480683074,232516635167746641525847254139725977229806670389682002425644882664253383684677,3464767862291558556376239954334908585710599529862484856641888893973064,109623328077742219758339545200561737551474748371541,256317952580916272591188571,232516635369965989191029418484026851391857831944032620714691594658519456854620,51629064439222752960934884870053796532206696704434469187007076,3464767863899232321217138343177573484293110926851093413494370073490029,299849023030805142542398062,696981373615975810048128034555024592482940,36159672096968040821374,28383378341062511347146084336671507067967092426772112341415937047780045439,2525695110135119783458046685825,28383378341062913375923245578980393680862053434976948735101471824121082499,422945295518218089151172161659176487170313547730323076926850118276,85080896363065285325252525538802053765,232516635032899183736995067639881961418123107365194878941053107346953519149702,27452034198080778842760,2080014525801965721247528984259043729519242,1904776276950936669190019076482967216415606809981257290922155284604169571011572364,29856974723800339592255804840260237,3783299521305122776650426036881,1306838495002627783661404677102453683696276,3464767862894528247629579650473650004786661929476835980724810132927125,6302375998387329854640830219003727251495514366125984461462,14118260696385844297372518647476893,92816594243073099603828831192544994933543786984095,1047161831863207647094492667354592042137012350110830187776507744821019959446155530562264019616,11240795292971032081820314341536820741876396706,8578349731100034703174380920581431464021794533229474745126676755906625306496336077119015911076515,1904778086533655240485412701150685102053695546922869060977994665548693759526351539,8578357880736456125945073071822171360529004426641957338575657462286239799040974898456832338768565,696975387951848370649560047226147463377592,28383418785908579617857905329486270108167375157632964289444880747156386532,93912721080923751641293153785037731672215836865259,3464767858875834349324101716481674488625389520441451567893169950339823,15603927260782183568026290785725192914827552954358608043833459875428017405953661907703,1904778086533533920725410523271610927362850622211538337112183567965604427072451455,232516856266280774146146830348069033396247137475673941550117313607951679665027,2139382854588531024339027538820,1241493646080764595533048503130544547869574,15603927260781409925327619441488836964088227495898077882246436968760521901370931852191,1047161832409672204977341420969413020510472965482113616308594038148360066451129874198274421694,10385831768339709411770577389237183,127827372120324933911640692042042141204682176016320284942824795588855955199526701156447217,8578361954808408913531768125468746291318625590509625058547070422403194355956465040830326765433855]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1825940855025661612155202412604419620237192288220036163230480632953488035656504788043543992169950897832642612154227063387784559804920269759177210364603881396517690855299105312756945968767194481297847591488319759895470126646368621877136131158913707305225852246305209605941692861537236251068223769196152124934450751287176694642816016471421284048633799045313893699235233289545808234725759553104053281937687577294284768933822936699311360667866132031928049146617951341793564177832878378304529124009682715476963896684192803463330473575679730235023436062682907880591998863525156455979010140349495374413930167182310136256868091782679318448193005726650579473037035356620855516836606578126093286423326982065293652868544034889014164815751108901378583950756845601560331804905842740811724537603483248584718386741868272173424212313396688195018626730672435326588360510398497256155104796465248542361999306514504756178447492916232232517889622149446796892821441416585689775572102980705243236611190036393084159289933717887973693556898247790990255472911878371644142395940756921071905963143359143946004042821729469179451761981106859588750149516492812338500818708846635587409052572559043574311188027142496893404817917529060868733732395568942468228001737105707381188847390363942288666085677645624239050066265388626890437197902011422442970424238850873861517275774120169256442432817354530114289840893514975068986117511898945054589242796690582664752324669368057665696821300688911795059729401042565961148823425398015521578703131208495161974315400843624565769648277738739430873412152973373858164944489342419956823733574090603308282376240589658514605516117332226108965609665494050407113301328516850086928352479789841689776484104733146696791339882300964129024302424414457489195629668809326150457113904809015751580176635510352215297237278247170310850313255915757539280552738827050844666862114910799369502185552551237617318350533931390368346502121636126780026656671166278333862248167990023342498204414762029222067905474638997190083873909920033283661707580572414865084876562330874611403585014447364187827989146494601869898115012877973740266271486024323274547680249195813559552143656588462942536624718642527602991440369496095322539758540487433645911349100223761743309198907272349857846483576882793567049920725551709678777505202849908607430739263793562288134284253940257828750464253063714854437110166120762222594354897470480125829801890485080260172834051614797686574618681594151221972444167221044455015285624830849833917477034170318892797160839138149543625808909033558955169262243754632464717292566197180551562461185339882317413033014627920126634624059617146611567003327316311490779638257339725186199436898697914203139506287304861568107530221315239161367242240732418692072320111648517560050446591185339517787641167500555558656363840183302238846134217182314524466952812115275615973278965657319116718239562095263180576981691712079944328276963783063393054754255428710560804288063537228934301667323629826384536362097380129758012050420876559720490010780271620020358306239572866591230926845945868437)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [15603949495577415134051575555983028871938294910900754114987744598326185767516452598971,3464767863899232342166302812705963155719828076134310809460122563032253,11463955216056524404953447921250917141365699861,232516635369977502902263692639601781396505185979791589609569576949432930186656,394955044222401076792260710394986830821197564569704027143043102116,10348787244496317411541712676710126362160838054,92816594852861764369355305551289232961705738384809,127827372120321314084148122676930300355282344419203280432126476092213733821368348458268076,127827554267770184336330835151157395735101782726714596798245630961644967732064847332816327,15603927252638453515517076223813776468183510679442207830863303797801029331227182544338,4716002118546508917489002756103217662687176982703213537728688352503347906880338593549942599535272035116561889,38633489355135461976149985150462543733178822623564192824091466234888481021292565785805646433956694509980555851263]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 147624542864595433076439888514837399296281982544162114941790373319504157110162403191121968022144314231296138381480459303377498040041155437477717794082819836313361163050290939933058425181162271581187444939256689759825832998351545766486491966504505162352767778141206027301918313105717802067582025412379099449672746557548543156964478124900818660138718314477877274956251789059560874929600585360570660615266941564239362038131229168002076207283319075217117361082534218915644284869969017287859256039428399555425427663298161846302930464344397716991106813991369717567432269762744332889447310107909106703925348082547286297538819405587815771207987826738449908215908676870481520553819301955479573653243770545425610177540925242593311246452326020068860387504521109111549371748366555733198328757547195563386368781367322330377807141275907510462648979875757397831386193793846535104122036453119904225549448898713056502710557041793782210271348722413966251578563224320840199766026670589721525133229033697867333692094918957993512679358940687786201851082347407747230697717959472327657832930291389708955339000538906628063946015548512403636020691290209104286228402356391167475338009987815388158853460788249809533875469408226246737709866544251280499823849952079782891961734962356400493406610522050047343856696268173984980354045460876984397756810759705124197710349293080510768928000781180864620694941020926492776175066089908918001052166664560735013291267214317826815891851085372402045950745821464756389182849412814025762298339322282955454829010501813327574436349375555387172560990529236435546772105712319010842687851169927631296780189955272550864371299446532487206765671689522933521428981149825699555586279660384335998464918741365050593469907518453161746608780434035856629412298110271579308314399659605197010445897339684421087152080267698811545281965192849706235510211865741082970446395822490935440747215045232927152695224327477378284890082163575356311522525515159528078812184381185244566393047200058430004428748235262490154394741613936683892537361188516754503383997272734741744946190629821886887761180927256817347362737987329146731874743411146571802685878487503522798562654793455638476016625516984394954411320047544477126907780599273197658804273237442540685263515510054630668911825262174596438080429372412446613702381279255047393980837808484098177683665031474779448896360842902591272209792660696257138021939410990195259857615810695411656762518910288049224230172176019737254406125425009546029625197147179294392789700782196914517781646417792521732930796122052870950591508257791635538815400369086073933142491995138017115148255743411681547358820570892981802465117579928422163575070568219674580386685728175880262184283158748871937037428491456183893053728568000599845834746751941363469732229899685955210684109530802863901839710209620505594286547428219196198781434972448291609694060588)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [28383378341061706897225039943852620310224298872904538715882849575193458385,20690256603330464529974014958876372,93912721124446657092389027385156155646451521599192,2357641081772575587608109084466425569392379,93912721124490525348213296680869339285735009597188,308310177638429583765124874,28383378339416203222651197725223638162760090669733707366620519250900465424,20690494342226901194063712076740372,13783210932645344674584771193166245035687458616,93181970294936043341008060450935683013611611109178,1693409901542903706927601850759614020630332,20447154954256502023191889649481563,742390227874991561845996641198622026139389222843987844,15603949495576420581526866070013976355958557503126681602244886655545590417925841270732,90623807113685647496735607223853382877749234284496,28383378326248952005245667583906813743023462002854871519193065219385374673,6302376029813362028918997329130338899708783486974775179223,21238995470678113669291263818436957372042997822288387128296408668161926353308211968150720861247187456852689618906892146227199]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 51176359605350443311962230190844436537526291112745650642713079911016965679974724009955560765345192247144851153752839286876726672974741111044728673543750136495974729508850413975574581223193881716709161296428580337623303699326476775419870869666009957133623484603344948170840663196889038521033408199923520768165042379998141215167775879772405548810704270150805149851490648156030338073244641618356077653831219586796224452723982251923458189241270003803596731629860163173850242714061594429243877870638014200518026620358618663446477220740480985234365089365244409527846342483737343967947137470977972224806766614201943654426827490895593744944550448378642447849498470112296693165360117240940529938154364033886386994222652894892644799869328665622072496691635297387379967103907244669988153496839327987366815089933519049349757597495337692138195233312130242600476373618658579708517589607312497952502281249137371693168852784739597938283978149986346524132318525515965528365075350521682732913904232168073955135347167596215839988392915719620734052404026611002237521130831245274691637317921874314092799152584531490701417086590041513694168463267437780540753574855556103747207114850374463550741627711221051576891561703926460520516243551410945702118554867457269546164989497690056898847408938382331693044273582451007303471391879065647464125381364137938589691498293211088062221259408631201077654015313422820529135611628136012564202975857907040053983944203264046912030640851905637422646322177897142973478122255727006836242793370744182102937892993776302974249108334678325181951076273340473594926960477468003897249869716872274987187311634193632799870993436699009420918108473093150420569439450256476648305307833991459678376309476035485070700787267534601806221022716617141418915683251787857922900051463270110018783235300049730754734365682707276875562841687408258117864263685670444769083347995172763495153457720752347902469773191864368818279980556193195355083977647683716920523783950660891849612886926826284959425053071308996512635342843344078539953746501241770887365429744382622170397383733952653673361127273763964604542586932458089767375836149211885419507614876101947216974216954812312545934449815077564311919628189369629485391764160355107755569829300687321284967646707629697377426301852938605157912776393545363080818304230566628592572733027366248727632814838149643059420379243014061694429283375735425947207913160143041205125221517639074003141581216577448765443944837916396295364231347571459536818418456592926339539830291264877506264703487793524188853918082637485072824121957864298619636005944699802981269988700805571828288734472342636329464288427285809119502580609565255505893609823628295830795484620493025382041733222462508389797578910509567836292620616666017936300649601873937930488266175420226791679612194688375192629816039142866351678011099702497352844556986427436228808129242727587645183957542729600449264078124329649310477)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [28383378296623039751112141409584633911375592745966788663801264649316251683,167502849996346751258083686510249818357,51629064436231061740904442735585683577862913232877997762984182,308310472894504720279779576,232516635248646230795593442200005268092317253532821908514832779505569220180225,15603949495576421066819070115184062308302068822940492531753348148200963716697614629186,2297893587181972508024955386180,742390227161618163310932424396065806576717565453580638,8578361954808348175478878528455328074504983997271717133880535413133783562301460020777817717258604,1047163324561506646598398677632483683909889032087072376712181803797274510293510848379695839721,1904778991159217548046288019131183482159414980846559501386635018626999001017137642,20447115340175244891023092877507051,70273941133789988253522971095412496639735541570695715506797794817683176540536975358937892622856796665,156201815111188912621449787167723371002,422945898561421233216586195143017875119024028210806660713568713212,127827554267771088961933679719212851316426378848735429422316580741579333317748997472827903]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 16551120232344370757996600114883870172180438306338593040698008570761689862667374234323434877041842320554179667698628027173825828705863174992114168712006689963240338896725944768921353085207293620577032883430006566072071585815005336025908313737830772091202279508548846884502144204539507304143774171386926811648774306569718303760620530993381212181585629347485058725598682086172247399904477091156539170996897521492569022144015517781896979554933855067046299639050954719056397400682939795880126543765621679770840973455906204566175948266779236946360707782068714457223886337482022004621533674964564648900022111614722361419808229196632990629103167338063264488610328840378021582929624035696769043822693479395573797096358670155772033252780233163626491392558802178324237788589695868298024367238479103659458879696823305494701280955221739014294101768314793556887944892445837782182396532603539121421281429047698841443740529633989319453697630612364924906980778893146598703738732209712230507695947991607366608009641138367413454934023938361980293139802333207402772737255076076216402054283362157412839204650895203150744166941119473052245860685488405383795629774477922259489137183631735987419544840586496990660338973280718719995210549931330340141401018580447578040996019908038082206698198986250349035202114809109568916046485861769006290164958011761145088129905313990644758879824414407288905133567673456023726932232201671283865081360137421929914812198172203506432677861254280918696310356405633076708739474643804392924056624513557978236384432065889317550047797668733879553331870729165976490949622055526042665431121271371661433667946877061354652129214213446917718783686182674576993421001061073740800844450436110528428852764581649653132385909745336064974349475755746810967757611275500036341066008076810062570421370608307316475048805648398619204020879367223150083933994154896532289340040023829418830322254196399046474544024043161390623442047939509296091588612731894993826534667003147014187609428114890250700285023936218085222326840750350904324719522163335412876035378004318438946896454724917774999716132075343146012254884001409477898039223358272720239999929835931796591714798683349798449692513808611212699594296019637696837280922508444992065983383625644120444401797105788088253836719659242803199438912176542720052542522917281503420840477733267879167129350783035913210860112863117009125607068441467303343359076095775208642806925219989900488530185649210145442857398706706948851893806368325480409850476179629779687261568134026765627051252991954882164083982154143682902478405645971112406414736796817736579107249324750240427013647200990704110310584652452574327097542994441592703598524947775633121919775877360059317211211663190505698332089072992428475398054946943135933989468980337773138826556799498957131837010068520182308641705843387228922477253463605644104)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [18823957992635425298685299568196389,10142413167922388729463825463950118,3464767862090151856428632172116746494074387149173149386492316002204591,380881433777875122499961545652634858974104312085840405641881514656156224797623,20852704107498876407818935378000824,4129919095638926508367939779513,6302375985597807511513395147719416540449014869596211198906,232516634601526872624342677424261730751423139894757799827265882963530006576119,865763422181000892039588008052760079940602,1904776263587524465901775429816593671639856301508811541625825180214313957095324671]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 2432502771367631233392328601212106843254389600202353699085647446727887238111128988838460981981745479773571838456654572740508195211206864406910115141561168816563614095686464793854724801875156868327388830574355284584397877734275710821752026700984457158070299223510188638958938546235345470015676553423651825800224379418042599926875919109712949253953875034326476114357587236804454069733815314840759663854020608941719845433780125188114520883535128373685208422125725779937344369105525503657239321474106549866204924847424822778565701354637411978980321549739739341761055791387609453324991566468528388595165146894850493704468853756071408441766594009804596216021271311023297105107265894133864026595673832300362287184438230958074139727024417996948400265699270970084862577648367728559137000060935739162139419517306428866857595217383663832518970547348612949413012206385033408169320101080483349496001277738179281232954260238640549798633411659018702955447446222045098097874138237883842157041691140943744448112697562737810647492583382457639539688798283021228427499209085358584460785055085582869459926612571263583803619742252701996661038265329912620212568102523503129048426458908987569196453959611185183862187291531575510343071454568917213329850557749660219753992137982351060836786066336087641378520429220917405053575503516991937420360989468447168874895513732406127500254750100265654365946735387703249619252135423731871943125609030376115223721208943098749487239297760470022956774429080133731911540216664113817604173886873994093776478549215316557274626594706637823147365162776804422459962013858867210060371972311228644017912769674176083729466203257292720955285534199857413631123934939799452757697914557115007802218167286581918999153213999583280324212234088201077071245852278353860284727605001980967870899447461276566961068185313039698966052504336697431116661970512654266585344149701477622687480200301811927486620858493393370506219446426167050476809551215847287614525802831902533502947053546492903073142021479441184071628245324306071045604310535865786777016555750684878782301091718727242560336382040853714641113074968255343844307021269187061125202327581589958861270651958769009417302796982782035333558505984698639918401142045395436355489028128120248278726727412691311544393631064083128411438898106308824965185242543765560489970343022445907353263791181323369912175807373750857838882755683314794668316077619626496782388054558657989092309602766943060881908283933358727922505176463380097007505488584171564520690159719245538737311340926078477960756992687772011036589341604973005905685889721506085171091927274957638884255893568545358960955500290299421583337157132624543290342179294912431985555333931191742394426442375649190385301741955682272843891622684515041185216053746728600809067418761224886553385019201941847118359986130541372212038648686648387840555022243944013213191112168)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [2357267556533577309176223480916,422945295469253069130081877964914567738357163220356522571576818989,422945294488315232616921593579877776282908339318481244008081178061,3464767845818334718228866744382621208348552598263956546121983159352783,383170292175554483747653374970550822780598038802742747,51629113488020064311478272199487342492100483703630602647289314,628645820816498926459479030371256463540010294772997507065041403373,76738991254134389039796247067680256345210323833075318873898482,82962075586696629086989793004388650136492626259684065433894394,3179181153289912545830119587323,3464767862090151856428631726085506973736095719229745509175678443896318,304684726615638193454759423]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 51368625591562983804035767605647815608880797000753330825076730784138543065546208896691630512375213650848088372188587926582877196851970349606749301624052797446702726564287249935253035439018546822615998070328005814598318389019322135517428594178430234745164833716218716780964824236719567782800375131053700169877359314938865676019026790958479695101899522576085907654256916258520672165245173258818184514816375655997572792281604724790015949613387172508660338822688077239746465322887147871025822093078728158936406312553089120810802365438355212256115232955758814968747068476851706982671857492661075547762708101031500187607620981601223571661124580447350836856837397882007544099660113174300855580850853691968910507619200234104882913837472534820843596582708031060534364406182436517193670722419900759295411040040596531736671312850311524341548533997264787090960288275626825133070902019284473478560852909330708624453972532101122620159326999221041309321076752534805927796798683970917750759657675777427352250204608198907097537072318301666884458171526349524399116768321681212443353922785784882482609759687587703296347059728359687724236832213027829846934938091069893498924706314447153594344819994515642181106076002414686282024932205850984343105900522752621737436341875812957651239563113540551950949778205665656489740232156252428636410582359493437094877148489943694441386710356684464003432857433580487925691012915066713362926365759344021381670277107591389435748897382913356097835543300238007996643361653201400032162226849136462379299064931781305091152982507136999347919227334227781465177260683483644373946489165422038855346510844453275130756629430822128395384862938495397401412613155548746217552566493608623941128851416373513091445606167072020537093527827919483050124118060852788141310302581799894284918084433892572026312552710432816224148384471924644626549868902684920833612652098479401217517169499639481408598418312714975420076098662365490460569506603589921425173693399019490491179851731369083591446000121554655227940104399207211213505329058390611855800397967481911860858737431981648335224709196703140734252825540269763150385800030591555676794613026599488669431037470315867054282511826834166103808858057499109271176402429744589686374219142036251615327178906812152660151907571667768884681120247094392799233999315346621351041595581214484408536222458641821406872062763352570197361401696878039967933191983546381456187312222882884040395892970629710657513778790299989601004775199885271777649095751015561405595816731798267216926170853483104225183498548422056727969209560498421339214843823264092269984964607394196720998655666278527254804880779842524131549555475480849460488965766279686745671898591526743179405738879110183666055644735896525353826687703100609660445801802031670343238540604618536042382539691885670406280455846145420329890834976023659090024511874721190734116721417043964994525819425179727354815982838112209983898852)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [37192959791947214536192,51629064268593168044003364543500069598846137894217948846800458,22828264259915904107766287167155285581326807559963549626474125121105640369918304271948,1236231261293539832313176772345211210853254959723200083,25152703707355505994393530642677332,167502525319324692124102191981284441687,25475944480814817207829395441794738,276877220794718876200484532,3464767852448278385600014526881671772964460339588262979556949919448758,425574947808184233476800183,23319422840687685451449,11240904201946239534567874542024647284098219708,29856974723799454148540266781785790,3179143669062061910571241389760,270825064560115206143393474,270824769051853881242336964,252571494337839955330280902384207969989,28558900509164714061609924083760853,51629064436231061562596503079106191448922854060386548494286817,2971186667128732985183248465891,2466271569954772120498770591716,2495990595001978371718526418918,28383378301559955648045265217782077520669661982237379964644025700350607335,31584104822205691117544,6302375985963182920846120877270337748627815377746226528234,422945898561406259034802980187644143187542149487518004986424246263,383170293469308078674517229515379981398722312288747519]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 612276373011864492503068954026135722652114267864732007467847558879430471451021487510547360430392913301566813604195324609548290458071697182503434668993389783079447282021408742772429169793728831916469229916495247161586681407031322478600870585239280702561569414577106959258758342479026921352235061278262066610979839283026200733124126944944088697778658207988698336868191963903676469291363501700295226581400000386392480860904085358640758983852181203351708880697316580577466784022780459605401263980267148798999376730698090966396531791998264629777867164748881198837968581696408715905393698116311809389332458737809647447401664056189013957304307263242858020605002861865219881236716138717492244740074967451332887159871457310993659696422771652095799026259044204630693111315939379599365791241221139789068955109936471114976765792074504046041002601716032494167737149446344032525492063737978758635471302515744710256622771662337406527107473417240212693097959875600855820166401367160230483034641769177249174282818876761280285442366286414420962326675026460181535745755652281032632449206151047392178224778284426008905040168672208821955768124879463725264690315830277646720706462028335533863696406875901092412148631052566226589969618580964866999054292126278041021772165238244725662894194235333602029840538508290853451653885453453643895608060009285328489587159020995686233489484326003606033213662647255264623735173185473487444100407012729868345851091528041814466857830556667661492583235060453846545774848391355106191727438725786927443373392795529701335061506417379017203996278309869176849740887276860947232854483512731627789482374087673671991257730270114756878528119633283799681773447070930906173384528751064084194451287370907680128007814161889355688424486773551423199892145042348811552786678421960352947400322076441660206768321194874396877374052804197526652193002492815161453643959312636433783969300674606671937329806707144788227651509887807308337754945166870852569046223398676147857925831696012921722458599959985084712031835733582897361974378916906031531912382361744644492195075967657242008578947025516947176880326418706366278381246091534843886476887827653899718035628298475818178640610702967841482656838095377326203479815082219788577363526874114061307148567704197609449820719870978581480098098254116069689206961408979748377283313292420779312331885605733606995969817208989036294911935754712792531928219193279653754041147233519711809132757592894240781253571155105886703786848903431210598224249584369543782851698354135695568739739882078737896879037174771114999349910072683359812364374486370058461939339732500107828535044828890181295088101812039276850767545562961376120568553407390850460063367846841040868878847759363787056938376014122532572803532720785824386767642188452609056815380447125911903693395043615393190869098703814595011377741785107381097530522818409040446190393950916193916327922373333148260134205811114091426665375802852364)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [631607277945756658586032111525663819481131,162184639830051324116146961136242278499,85080896432393559910628975008767983783,207399393510026910251946095221135481782913944386064408978368467756419454359693407008473263,2831203454302687107185833516137092143565289009533378950330473822845199474153898168,671442195246530353200498797452489325852294772356396477995591581882,33832327020622881016240913838129339,51629064268593168044074143273223476369979105998296309446918340,6302376009349751958505144441977558251074615177804791070955,769333005965064434950784420620318374495522068598309101,422945295272982881825030644654113156871216511990455778938442400024,2228535090779595582482363760922,46773449806549502104435078530350984275945426698538,51629064268593168044057811716293673862659709389463041138934107,696960766443924451971751428546430065131891,51629064268593168044057811716293673862659709389463041138934148,6302376009349751958496504460004956297900740431912968831365,459410260233473144847778194,769333008953827143370911039447602201782103462824362439,2218539683984724825050440319435,10385831793729217767115830553133521,2832502324618123503888059154900,3486193911581033170746695664086,934058322032079400263611650132903294295205207564107134012686533901458003609038146047715317679526381175264,8578349702749088784674561222490576536817708054199207464684717156239418440798508330912577453769203,232516635262058730005991883118496922466494480019808343027853914507685019959806,37931100017157133025791]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 61192352216452796180025206363176316108148829397108066381460720526464798210439789607760033935750694696867805123763098695668126331776006347200572499105651261145647925096140524057146688579792266508069048273610508811324759639070018724100550087340196350194692493288014055753893613298802856425582876038453720324737780996778307494025301850583455681359123223540301652671035265612409284022075409821921696393746406475938120703977581791220182130176013418386521290653137512694725101307173269046205436310913456355640685562171466298997483493453684920993965041770373048506960736923259167297135117928661061291364819845235470644251948717756587321904450096619591898127234336567978440050595000831179205128204627876467512016940594878901977708104159334347549320169869658450893197105115717114433859806394568251734006772670886231108097334850567685128135300266368154638514134890985255430707673030783040150783431591391698807133913339380236955957293534165739684225690565328767837199924248007274659424738238031618267896911328155927474445234682519975315260092358747990853568839533950761328220252776680146693521061199679330906951958290095009386888745504714834252201762607563712768863783890041177025587438891426040573526732608793057044158063526875185203517513620500971910774693965970799279298446394599157559802371556163771597625259383129676315824888686334975657403514648858471144995357420246384957522142440111584336459333689477866781531397662696084366288740568006636185698241283606260471879248345030027605833791879716138116950388000398371930801232903681313722171381954412745328995490528181878309501711945495287893779428985440441677119377454955996949986395551777698407545391077196725254938059205854097495070477151805823811065251077216767702486732357392484004532308551654198501920405666209744779360763425488054096070263033260109088648555236693234204074462923607104247010455450619909167714193455252288667028363923484993895957129065966497454122423529626790379507351578751186229793864261037090819825848195950824043252304292641433902309904631132252413362816689751031796298823716380411256156479764213708818958859373731486868129348167418173407556139536869664796260126841019186858255846744049565514196380398836923123501773619687108575712236400752638239585456580529701048649856946883395229160113787255206018469543545440075478466580637440974702690058936064626093846154432397699909363404346874553605281020635756996899140621106264886921492995175217007459353725015117373445679963931463881832382739826931370110795573475308058913959178581544174608280987060386339575501837766801927289709095000492388218147128665617445780694496565992637120551877013785466696680030028190029594635403246574148727569976578229807026032246854700294356372851774364225751620060450392970139629290392506862279507648465221554233260682048179338035077387345508460867084409023691749832715281895740925407876371968063458011107893218110317283258768221985702421293093383918223313519835590422464034227659114199486038973815823273832)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [3050406367900273920504092869222,3050406367162404157555710804584,304677644146900954252755561,30107896884559181431402,34535439787401395225195,422945294488315232617278459948232324566219748097327238364026290796,422945295395582525094301824130763637352323127045206537642519216749,422945295689821668940552528494367688436875645357761814488662590062,422945294488315232617278492623980423374936754428662951384653415023,167502525477800362327216208232658158194,646734920091502567734946875715541136229500690933007614736653763190,666480974779357040240806505906229342289293521320610573096837071480,673062993008641864409426382636458744309224464783144892550231507577,653316938320787391903566752445770538249431634395541934190048199290,166172485670591416561054809473175437947,304684728399065841694851708,673062993008641864409426382660385335050799939162844480076419515008,25317308778087187636596534089735964641866605752419959675372567408523987117910935093890,1677063049808832362911214730312141564560004,93912721124490518127091162828186719326233911149189,28383378247256296534778422741414594817620773489534232287290323461755519622,79750602822361742175728363335665348907401322558049552513548935,2495990595001978371716375036556,290166990302589734903628429,270825063190952745406743182,769333008953827143370911178104140746994249772554961675,275668146175924032565723917,2816342263349635412052780857872400048872150414059651872910593408958377558146990881,696969406425897053925368457537443566371619,25962752094399687247816815367078692,14273859939618163003242426635084728682165486373,28383378247256296534778432974602483124519731557510564170287045584075277095,154185807214243070408372906717032211327935185251937354666807993473383080751722304449200970,28383378247256296534778427127703800570390727018131535052933643730854789965,28383378247256296534778423473102115566789465184231056134900932455616889678,671417488451320658367271413478494302394874222203568076896601031503,653316938320787391903566752470363446840064127681598698399766332240,671417488451320658367271413481153082944611793633234642969954272083,651671433763466185861411783290464876884818963245631684609770963796,659898956550072216072186629203251629409732642573799583926514008917,646734920091502567734946875742792825369870755648730945019725136726,5338492385390314994576685328731829136942433747996251256170844152316759,4327494385372166002276672263072052116476693304485980966809373485482841,4327494385372166002276672263072054774932655158920490314970634325508955,46051916393639089868150284183543783811213457861757384393065023146185114461,422945294488315232616341589062522833713723361249027769813903000415,28383378247256296534778432609227073820372647334595688315152682692587209568,28383378247256296534778431877940971925972794459067954246103259293330096994,28383378247256296534778424934782180637352111313109836253340014636762809187,2297547567102954840784861247492294474177491188088799489537563497075168615950599012,422945294488315232616341605401393357901908061761548544182267593574,28383378247256296534778424935317474759325309886691529523804989866409640807,79549735566829368391285618078828390982068721444019443831063400,1531978881575231396172825682695965390624639104528082211143861292156851970766182449006089519978,23071475821360213295536380787690698207205302938286826804340330162136303721733295326060,2816296126886131396282459260331224706109592632009180044696489654141252062597497713,28383378247256296534778432974602178229524884984342913193331279161908446067,232516634601523581212904845091652530723139298789220811856518142879253953856372,51629064268593168043987010384257781457136452089793138532467573,12750704599534507285691458634382208503318358163132420991264617550505093097080004126755064072029046,2786699488504882466024346685710175944283421695198797920935636052558143097750209400,28383378247256296534778432974423772267936721158560812217738497659279164281,82030480529065696252753508077360026554057740550728259968028310256113991600856824147490101162898768764,15603927209211340204414733655730541234797398012615866572100095180141286567134605788031,3464767852448278385593070431448214388013600096865206480660933974606720,114019022379017245646701353149065842228236213913081969568323632744392521633308420817697585131025482626,3023906820313102024611745821687036166693481168690466258472673003086424749793788805,422945294488315232616341567284451350783568846684794782466477835143,422945294488315232616341589051889009747444034265797297936081535881,696982703249144364863014519705423695365010,310731128763125325428212628,210377886208024209373021077,19269194240849080712955237728371405911904666520,85080895838114635157125880259350741914,1904776270655681177296117055018025720703908915808717667801230058393293645871727515,25962445012733952538744327611401116,23041896886558697577210145881342878,10480949506504867323269265669040263110284235409288448237507079804438994475804569642572446117577634,232516634601523581212904845095307310786876581219035734596348775829294241727396,28383378247256296534778423473102115566789465184231057020452756379260601254,696970071039894946382862043457019874263975,5338492385390314994576685328753612525337356949321398846274718439228330,3109834742898240070094595474348,10385792149422749001145461331379121,28383378247256296534778423472165413483072232611183689569145822867460604852,7009756080748511225280861971928437183819591461853501491705609919044634548693326760083886160023029740282135484,3169280048465509030704834200510,4314014412038590682379338889485454678388389012075961037269653148058561,10304424798714567733427097402393543,156672423396292003619149817957163591150215682862362063133467620963040641977995141659411413,6302376009349751958496504460876473339702897692163934438358,3050356800613450082207563695064,1383048447557819633495620414372115571852249,15603942084877408717289703833964223845112293832338785298381934504397685994934707864548,2379065197926025442363055220941410860620885375203202704433979515876881164277695461,9991561500733936640761636538510826897536599015,25962752021863400093065534578934760,577623728684011913964438170048132415020225784576397260476012184553,4576211408288334827,6302376009349751958496504460876473339702897692163934438380,84416120086055108509473751534601683950,345608982400171846936472532507971705178026504716101851464279252988980672513012,33059411797997385597941,925119031490778130268796339955415033873942768707631149816450733687689859378504359988624199657347387147263]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 42078483457907522414380248174032801757849482056962036104832051697816794179498129776093923587138457465428772231932539731715003374528167622119713062922386886412858173488565931494807381932636867952291154677928816924837363091505834466623998526128090420179263306626197956500102460839764277475337571634918574771004009316774616307006812775695843262549318395723785845545736311174363007523634453195608766099371670871106663655384214761825851704543354698829683264867244143884965701072629822246087147330854721172011991200638555794165421659870517659269757707277855789179928634812347907037321426378352394118520979307272711989172435950809784461329819013184375963220496685604547227118245686594604679362165006942788621898569142187470696093842759538710219703829389854021709272578689260273757092310455684450781094869881404125205986328298878964827719705670509444514547982742697838578742058103866722847638389712278119591516160622662375199250761247660688355523988843369250993812462750541043218570850001128828575812510147084916914246395333620697236590117293590500804626845140611294758549757634838280618683501643774668309101515119308506802379655323868307780363142319580973925426511565563692089925687838172614857612614505082763269105119871358752930690053887808401833701840186297835368168275651066996556178084791421894666206566451687819792213026786394492817472154745466557318655005985925810189517936490224766481341633024505114204008533092136075194168575867919496095364054741025485253061676609210110940221967334289400236840649417762736492261588173711476292217745136851489692245722683846930565913977295956042845151040240241749451622117282824249321370954496789984467819646448428941970044903753992203943722349203485320962328152158563476066771517528402266256656887672205229312967396482139446238442517021816962060590720541665504008870152731922775142355712805568837418313231586555160082452256646163245058256949657149628662753093349853004327272158304538968432848295337749561026624390337814269749427305052703148760180255148365385440232745753564018263640447517910923677031934193506228363030266196056751953263789014605494381745647892451463206201110513122317283855362801488545416524130305765357383747713943935173358146800174628462272731646470280026099038809946336364231040727189947476763105618852440367181280814740245866427412012248401040316261553977468481954800867574209318804678417577461121135425976257931975031184396779303080515264428887067359460828431342884495516805313820450517717362124685522137758465780964990566506904201506392491840733143763564530134000305217953279135467699613539293556773145297265022567029660278595555041502423805485177857673645651162187619877159075907031776234249207723084431809368701627958556950957544780788906617157938448581447508765839575388819316746188460759582089653102045989412226423918859900448983402991349042313333930706863240445349012217950920003894057031998300595009978673839524939242199356671138461128282337409741794820225046686547170241462471446493803250698562873765466709560853769096157604733310262699341992395679457932864332811670384665773380955332974561070621225748510593778561882821697103439891246186130626091598098744512962557447847492358095857282207477395408374402990247109007615025436436496212770024773422190522938530827686928813488067804811396404952088177928890206062424)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [232516634601523581212904922928673222138961562989476940569643264360188667151368,422945295886127766437539045779476399158144225621196915013252465730,30992789678531565426005931521197126,10304702158944044785323150825931847,150907136388371561561667086467921290387359150130248,3783299521305050683868794799177,10385851586260670282324644115530827,85080734083975371739830841334800860236,506867032719370687024489812218967953589883358902090301906558567504,769333010648858016323382688642688683799470460260762705,769333010648858016323382549993404283836879671558849618,769333010648858016323950685243273759118720776033715283,769333010648858016323382589607485540969048468330824788,769333010648858016323382649028607426667301663488787541,769333010648858016323382728256769940931639257032737878,769333010648858016323382460861721455289499878821905495,34683500108955326235736,34683752310534458983513,34093276356190658511962,30256281531265033847899,34093528557769791259740,32322316867520503628893,37189807122656219546718,6302376009349751958496504460876473339702897692163934438495,6302376009349751958496504460876473339702897692163934438496,6302376009349751958496504460876473339702897692163934438497,276876482852898336198149218,372364058581574206751163491,280504588657459513487672420,372367600356436358984778853,422945294488315232616341599959533943158462478093380458191092892776,3109856504005696967994166821993,51629064268593168043987007725152752779987852828612705930626155,1257864355311836881521593861228,10142403264407387126731452153742446,3464767852448278385593070431448214388175869282050732787663180307285103,10304702121462621992774577547035760,10385831735698269488255823994963057,253908023169185268706937721962045555826,1904776270655681177296720416956300698043239799820666822627382003358019886345274483,77100497796108037216498384104569226356,6302375985597807745627663670484429588021351182651876099189,85079273245348761317871070309357372534,93912720471071944002687341291095684505139202147447,6302382017580574256772250024351482237805216808305446274168,1372178029771351357195844559624349263774842,279557723802600560970532782155229397353586319146524156625488114351197201024127,232516634601523581213346383423419253783233893034788699822644549956308728464526,3464767861085766479039040522167875821022434952816837919091214561232025,51629064385339379532790059186632737761278460980453572936123547,51629064346427263814264101715189180011415604652869282962523295,28383378316375522877707638860680378012790934956738045840046853485165987089,232516635167741701395951692722525036804055769356048191329642854169059819177421,12282972618374181837148410279374157755073195396415537181809907673283272975426616979987311227979222,3070244840157428127490381039064,3464767852448400991231420935545872492269271602018141549090069071971825,51629064397310539444167479007869750278692287082236178118657523,422945295420168311568759144060563412711730065232498819231904613876,6302376009349751958496504460004958716342711520118252160501,84415065212564653396971846764115838455,232516635262111388160547828742140497861024289095723209283853958430461438903805,3464767852448278385595264066741025016340488619770721634655034648839679]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 2384017062891536490204038809552989750336116099287684889373630008284624721359746930081446717934181290344112988961018394721053697408278581891363726455429117288824370029558364297969438552785531427993064456942982715294865812224223675789367000103147290806961885368235806546615377323530161371020298295629826916461539784490399807414627637400439727810737377238977987428821680859322322345737731371674379912682685470964086775558710809656941674587028039642862121834403839509304448603616983279311572324618317867859373142104658080247390472693369108076853935581620664393721729788847266501345302402471090525264311932012689994728017164714316254738376477086901773258955033501153265012112629581811632359777804642735398895056474040674051724746569399417649672441524127786071288664706104151133468296102891130557891821172386946241148536142338375443442859221632972046148466004299559662339388377134170686261491577858702601042894978658506143229542665144439636371975465266923886402584361619300473732747400708114856837398278226838854364594158115182569578186570801439508923077833801703846375605923750283915335341407362565179496352882061401011922769788018500411250334768029442982617806340715875042943842390799001408655388474674512793610420632122265389332018079524285411277845677479255758518060090957821243329686759840720543891879296447586961540110636549166088253809042538039567822905668283075882692090558371081881582859615423977833931948573944662264355474790463772276547362786092681379431672883654150052493856578312391383669314578634886582667253452697180131462343602470098210326091474109528961471763588341473560275102230114885696682614458079017541923253832284391803083408827388311047921331013329598247204445416985437644700926648460364927348496797801869599554819252693075653793739462481845545558511708361578333911408000903947526311151062076982339707992836158012040846092721986114842751091048487971474942854932972976142341274997943247329735640276111283223477009552783461084282492329741926387392080493441330115705848033611620503794419497536284417130908536753694986624694287301184939846503097457848666679121634585336453529302697904235870832873953797748548222306915050546859546600116171877486959013456571652452942709326227693194834953452093872848831706904312772850951784147228785862665559644536483782693521798374762125247052713103984374425520984530389467369358782967762769886340900703656036488392889950900543012957907480445355836496472051915872185313414838412027461758569784308005594027565734383062497590074405109102670651002433416283398885358130220312745131884130762397713418320293364942541381209135731942083993924258420566193868726582146736314543832402891454594590122461818625108975033315241255800507749812605299468967758108239948632898531939317020530771111707081932260598031621399515468665363872769129428921148469408929938111242056968685147102847380376107278128993070678441516814432963726543614932394100208299815266118682723993382441745016728681170494770631216815216205412277952468754386566346357209515395372917769196337597024077550879966773282220441489970012062648536469305291934071933304)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [232516634601523581212904845091652530723139298789220819112286922092641948452369,109625290238385477457649492281969434623558860064277,46773717306586240529583034647882011863333064164949,10304583255039596334212659381978957,301058541290275639657809771,1257898205234696014747891713901,13918973250466003738971619994924606505005046574825749834080342450362592070296978766980682148005747,1238076662218841188254977279876,232516634601523581212904913939707401735243164577713376948144551966375561578388,28383378341060904335470202926095079874082219991070700092999032674936866709,165506330457177641579229992759609935770,4327494385372166002276672263072052116476673496235836249242600481933211,51629064268593168044019698096545030719305335316876019574425509,212686865038479993867570992698153224102,10142165521885649517986879575705511,1548275169385907284862973248203240415790436243727320009940761079891121811457208814724549068716,51629064382344764372951694786243795337660743740399660691277743,37192960009647294957489,232516634601523581212978566523351300392657755830550392763041785536993007945653,232516966694222322795167429304162829812318161704504379670902451167095606265796,2379065197926025442363055294585004074119764770217941515460440849956736683278649309,1222349413172389511060021938021534189176658549501253669770051816314800596746041722328780294114,3464772801015579608228115954033242802151798871166813529439793218242534,51629064268593168044003364540904396545807954915522784904792040,3464767852448278385594167806517975584794705724900263004692979529861101,769333011451826408907570727769424785874292187811596274,70273840993100893416250398422598837558365782216560907588080631410701879194900625819408427643822721023]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 2437954735188299897021734765454012137133040769052562706123394293365984915843130886749094978352456124679662345739295955140424261307177813005586713588090509994150512119925566107518002371191130166880084612404651547053434617577596694722386617548572630413333629329388308624408543466868748091567679327892763308165636614753906960576041351108265516172574102208343537506396299859853841316925300249808432841575428696779864022785880698765986834841473602713406282950644066491612366148334183971180768549218070410624721444642911790201317313937211670084479522942560609714663907240308002653770771949936390998838660975138505311136752259341352953541787410607721972740353091795897644255079889700951088085494570546305935152073698408516368787421298443555048297924165556510306774257183775283800869923089698242143713824631780499401747218149090033447097140288402387346173894647838433861326365154796892026859765339982896329342108195273842805123278863493254640538165490113730927024004759434532710385403306840281202335776519191253672369257166772657141881944242659710952803696452721494927642359915909511851533094195850882568827177791681768546027205210117966299750296691569895845648986973820964211461682486696386565883038413126358876423173456329419024159302295433086295479045426768991507981923964422240025413699926717886925819640570404934449491057619628565883765818208404322033303803773082207027616261800578282009406450230184888809165833176112554280991327507376732574088205015898513215881647585335483619843449331799143631485899742633630952473422590270244984851600736672666484788212945134665809671162012998065014784569960949979427282640513828734680858980748707805242786973737644367278183497022262602017831832560520444084699806030275064743084491129012823398423027945115945812238168992566725516669185774200011297313134931790733672901039907907002765333693883200073721152666612831227879430778043485810888719492242109423524901261668635674909574329508223908253151647157799035120237643657468709400820836281490636457245103211643274555445116726248079153832775340151161448714743195795318186353787238425085963211362018017360759830358294195438331310855334222778277759122425605401763600151564671012429569664035807410247983797455284574567126589286136484622177792428354345803456188107451209020549144812995246877929541815096759246303657444455168050029516063362748693705776853663823671063643316767511474613705179624992543702662659452609670394344618526897812102868200255543095332732933319924539162827003859696321324283700240677813083427234923458831279297728043114648052307437170854953978941651108686720158128985146352755033387324440572922454669301373125681129723449749970802432287034541693048018796236781263105728883099242381192767086877539283862188462685558533367735088708699965191393184372743525395520924696620902281952822893040530934314279557218069310988142029971966806744601525976195989434518586280117443063815353242560197429413970974797935231753343304286491546)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [51629064439226773473279769088460759948186657936163469247039599,51629064433220366316366914170752424226803475130869892120496326,3464767859077143023443024959444327381114580216208393345496588112120010,34677838414128240746457806522377419645554622892891895187453699311312750984,51629064433220366316366914170752503454965989395207485664446925,422945295518259998441551822711452224735763444581909338913533512143,3899051826255710433993735470385886256933667784021607467480,3464771155511022215186345320975530643321558036704522360089948074199515,3464771155511046875793300778120655671487879699589998599917345868532188,3464771155511022290015229152317760055350221471778212966473694274570740,3464767852448278385594167806550642030001315871803795744579143267568118,3464767863496222645155248930824905705131011526028922553731085601917436,138853985637277652575851091280531799813992975354367]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 213598026979121099627356353720831349957704099948599866311360316962441352822527044448125384799218410928537865527006826480531802024376387723219328172754449722697117026351477577937120663145777758468911303597821445026527893519139455935765844519647566115886714896450376066860742293427308545797381262051100330168357574076109130870685769449408530715918817437267211281630443978907596293674105939439394457597852440469162822758395694004590575181124625523197755264828102740316691649087163015449897746288812336347421323808333962481848835472033931095623631462320864983115857908096165152840689979392024024471268631070270277156534472502488894840059268979845379763845565747299283314022668353803078359037159203732980820322298829840032831960790323519810174744569254458182388522312195319749037676926033635928983759444341714986315589149443594967123763746449305321323201843964195968872847423607939587756174632808951059002365258563846669261411744024756493227044984808828477439425640615011250794005402324860118609953141011276383428869116735253326488747531647820176373959137058742601469859376680379621088286709800680345217065356705662811488267819335931817634230340674083015853864190950730360148861182211918206556983988905969987737563040131660735915623508672079256893737510157930030407952060347632118372356549790406515568184155414377194036049276967206384492545125865012460024003159355118085582724054103774477969627805691012430974927382021692190455918272862779048561238832510830651420367937470067719478531515695178820273398459594742202645518810093858604694991410577337948266135547862264478474321770187026576296970535808374164526319916917968595217008990220626417573857180395447413583614890684510933245576939165584781647309829390116533401315884917077234094014308888256246734408819000562597028013723411403736099154898205585692521805033660447670462798798962464828678249111133053878858927394412886121774846109164478963237603319836684897237413552048371552701800667750272479554331237163092491736740760358339572825458376274123440882253364727559729020352582419568427318516518751649163717838397189949495374451809906627046705025512752788070437008380783403038527601117034814555879503023252634530141996338090825191526019617599963123911904418855083032212499270803382952663767966773712989101806849173621526348199073466112882947259435816238586140015920505187166052076931827848413664016170198801358027649017601486033732896216473800771485329968949032085572512740735614128669574298795790403066225690559279796344984432640014424064738405687127219032238757215441510247795273406956790007264727908135507967842816393832690071188820757214137300572092236478839226356545525769447249424722973113572973585070285739782317511214974930758708113368216057524808557931348662201848199528776114184190868680356943537771238778154079162670901067556857030416572148480752343122210377171214640055078022625388307975866005748821825667579334208732763672610325)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [422945697694051948880517755045995761413948823399195776980917963286,6302376029445845497603383077484368756173613805577247312537,77100497736685706404944485284194339483,3723869935314923277035865164444,232516635032899183335211453854621374590233210597531633613776953308109609945776,1677075682668208464557948565369922405452467,696981369477839309918227466236388059826900,422945294488315232616475562339687956165763460005835054506039855890,1372178029609062367387836707876915325094675,51629064268593168044003364543418939960431531212511161772428052,377257299096691424199887128021358916787305559917888758800840668270868017629977,2525695108216388159634749999899,422945295886094850864421200057855937900502914233300954572053728029,3070240004454149668970997861150,3464767858876275767910651041175316910063588630885682432895570936613684,18821509669707406055709583339236190985708851640041883969810298414502624854292572556127,6302376009349751958494510293492725265664657929367481764711,93912721015544335976451863029623900425649155656552,232516635369987386375734888238595509783839937278077711932276527038512537455466,307104349664727064778853229,304684727138066730312485743,422945295886103829233418047382361078743445367685170574874146425713,25962128096456232452716142611319666,17526121473371511968435389931473783,143573987278221692486536657732689775480,1548300533174950849061142785333348140919717868013100873275964806968327656494390373455554497410,3464767863698266887195292224257516577109097598541289741274080376441733,3464767839591425270807026085662205891363060395445315820478986112125832,422945295665397524911845737447243011221799867781748089633570212784,51629064412268278843591087937972581855122567014250746221612010,651671433763466185861411783301764856203174648089903244901100211179,2592647119902760818967964308017718900757794413433666358708174986390047758385830087228226518331055404318912995103039343615]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 20100600795312392105449901537902061241935138859776688106195040037866393525453978893313343800900824561393782430713380272370747836787955205554121254860549452556056761159376968415129643461721926470587970098062805273677563943753336063142177295142468203971037037949083822661890836129504398195791519546098476645256195176533397059139873323294255511796552687989495144295697829860272325123588235152390098999257280085665495214989917146632124424380600237089099151732538861859513254649163255146961493616422853634658469237268913137723395007742828486692406373769791592753967869784664474962217201105521092840838431727212382411638066929247986563547064206204646237829315341734420675167769813299384049687440503196843176051065940135203594392477989948760285589563550044287763925763032986919631102606707789388266852040814081124860135542896269369345700202892848394742922041448140565968001467153537884592160857549952862979107890539090961842749935401123612979280428967799884296784157694154763444002879161363644399779266609377627160684110588641487142220313190254082423732783271787612129677473358337740827270091745425508424560605246162859569670821706179772560077724799316048060810051113266380652400299905460287109519191804142326685718781365775394319028173474343177683909681686799197022511618469375464191807067967051659853704220865693838637745836211550749881127853961539015583589359086493338656387167065443935024044797115970281463508197188903773586381533601163967835973000546088953897121765216039566434687916733981119403784656292047934558742824561534074474357975879748606740993501086081525640613177164698144298805075164365733775217436623279246900403051884767887354851544725470552082077307537536388580383204206587983096083004708191110394030274298398822346159405726397141148375794604492710841545036222165078443508311595555263935547418545049425594670442631481955482839267937019300217148229598105148409181640387875534561256500534506462907860968677943796526964563273561324448237878948789141257140226302742850599229793253077180848387365111353597781352783169393193107985192978513500074194374853178540592961304467348224193533564539685713918086084701182813440156771393825717318579930811822968944210802343527699011328357918129061999544871123761181779088015054115745584902630196074907339851239015327335717596266013460214784345542313721174157815653764721172503610708005811043373381401314883486054184268809766928719794430569646606098041713134748946541009124193037639924744814604840140030689843850423822962657238108162525355000016802889916957232649602045468560852810444139907293409874520288315984578671689856864857345117990969901862462683577346477072348177767741869126645312930010416942248037170614875256161385422596886131620185485731795295792961332974498027555907203137959307747698926503728582259033294486133893282705927049554900731710978192655248535848533758831315591390686026639309813265403955228021614405798729641411877879451983040933381471489244039529169)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [696981371668389068341547059902327607151677,6302376026888217632274302726803250161271619577047858203799,301058836402145420894850200,232516635302561188621760647045189454237073536978209131056584236896002100874394,25318220297943418086815520432554314970045817644007431138993178955303576646789479976100,5621571825395396712420688987248997047267238091202437794074605149670577,232516634601523581212904922927941044045378822050267114048941869470936581721267,3464767852448278385593070431469992459415380809551313014803764752207030,422945295885981098171386291466560141546039901955605681136796093623,28383378247256296534778432974602439568376522258760226874331445355740974266,212697087759233698633182041022363847868,28383405305946494657872711727028168664462884633792537466811110511346633926,377257299096691424199887128031590677155687212509030663615045842343602571496671,3464771155509673565229201315379879590806587211274595605583681614171364,25475914766627096899858909533490405,84416120086082913803378940003683945705,83083889699401363786402350242930052330,25151356591633120091309050243632364,51629064268593168043987028324292405376324877757380610824621293,2379065197926025442363055294584987266538708697172032079017287841067131614612212977,3070196483124643542324197969139,51629138007992931489658333583647741337166778631991583665212660,23319278725499609599221,696973397761173752458366480077894745869558,25477222261018951406507235310750968,1904778991159352347778016662625437488641873668936824515930125971436697846950055284,6302376009349751958496504460004958716342711520118252162421,680645160005840641918593466432982051278201,28383378341061907764480572317146430325563574142786004865681983044842343806,232516966694256886024979357434982825626776258001026066709125658990468228107684,422945295665301740286698203306152095045784999572974005126429593070,28383378341058493021136521962810903655457603012094021533020756101011787257,1350389318297532621735872554061997642927615]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 321148861786755986000722080086948827132535415009457291860152743273298556693837983082289555948605359155750282756188340615392010500055392727799036310288443861636742199820260866398737032793306373655141230694243472226891723827367342544644980154019099610915596033960022035582718707507516438361972317068358700982247394969227169909336123949577753590856137902780670268499444058210853937970404000920089091668732636408283252186658914210562089326610535377865744340520650816858966309627268377569969372625668333179339615200387168711357364592525370693301264008149428215880665579722282015675461020202888547507147717852198804500065316440982260384869582908394469171343250465112225768120947096427813191281399959313295371978805215288359591198859059028178236859122292063436446323174532255092815014478572742574457234793220675831626825143891798415480144082644615091416895072298433297119400778361238403762513505294363174720711283917169989400502669187675229247750074037756550024278647297928081426561766960010622918286522274270789316243864960704964685987340679558082602456602858261516508627957665083756748499568631443888111887457969093342807791340834633129634923390829785891128633856899554859146792124012984843176481245527897957880355734198345089424370786104135706080532177490399437571748421879829677983205577693082108020213605282766310799303803338659620170574001890695492936829482207752794337863227278408888223192031416380146328383001314699482570554863734702861943731803370782277801252215148096220588916501789675207114618951370487221187870234682149817951786777710684961064167989187062884158351730887874561052594840150296740113882466776886929466601887153046576748810892437691488497145852294787012561755075032181257622472972961429242294833162145331804987092071098715988513038279020094073839800800955515914858521796531679007018250868154385847315645502016210906589553784400837139606347784897669430239576857296433259238270336674493719114185579381679450479204118869980479852772578994529738865847094297858839729170320702942010070492277554317628839515986049727262706722041447388224457976210745208217569043562625397386918301864680684450534363304400324909176304527598306811660547050292599075592954215814918985281680477058332715317761591560505139288984903615801805002742537584943401645470575461098735791983634634495669323900701182612037846000972393489898440703566445247129981535599197130584279654147099112021971825371920570300833920268668471760161075260404012798404710275151734648812844424124028541626971136224218604815327878449254459380741369729307594650261324848105146090025849507459550196889682578465073989627712942166360669318032058986401200559657177197194014550077656670004649404366978780555513427421560714502535991051469625920931695031357108820636761751064890939429475656277793169835003090432845893933855123471992821616745754744788928413885737047212649377155034538983611403977910074467641006024402536634169536447347845059592992)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [28383378322960354278544616563448499305016239983258799230081956271415545437,422945294488315232617278459948229647288152066076831277326856539742,422945295886103821194713016262076865592445921535886720866714570336,51629138007984162479834348166138519228170480933873648069955170,422945294488315232617278492623980423840409463345215481468706279011,51629064439218734857408079436037776401120824361629733713006180,422945295297553697773733606103595185251205010435935369980980153957,28383378336124792447168257256821243988324540977727252303589541966882197094,28383378301559955648045264121522028731041661531306869261720926320455503463,3464767863698095247694715244705385762967538965485759612276876440948329,51629138007992931489658333583647741337166778631991583665213034,1904776273085230697686973388119345245549239677924873032055912814228826461469331052,422945295885981098171386291466560141546039901955605681136796094061,37488323869906533666414,232516634722859797064762710001576663364841705442736931027542210208960655314543,51629138007984162479834348166138519228170480933873648069955184,290413232168704277632208889275074746265734724009800240585452654337667724267121,6302385010738782305334541168678587005911840346196707036979,3090491794200096147045475352834790827973247609483409288052576882936407180478172981,28383418785920030007787273294601818386224106187844343837411663441971564344,6302376009349751958495839846007063839964288519584051285820,232516634601523581212904922927941044045378822050267114048941869470936313286538,6302382017583429051645364443846028749715679737504053776348,232516634601523581212904919930402836319959223856417321650178801335169855344624,422945294488315232616475562313105992448012011532988389544562577394,13785099272459736829765829198130256527155973373114352801400074394349177295387622153660131735031807]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 651213742331748480004117346884787543132927482684351172318418699777626763331163530352562496546330462535211333367531550756601998675532050681944303988066180652706419018446017306304550242034511896909935732191212562643771694954055484977502818275305672596253483420163949899958990896620247074706257205826433229309608300739047580465371807856723525602925439160277756184105101201986717873229775621627898918483983464575111151125911155079697981313778225945565694085381126534965427743997489519244390518672352306156576179234157862036224655110252822400658000110692219617642632396529630561894788547082214634715270603371488294436524067959875468998805682100163804769867458878511419240850076625397995890096523632566614826435626035941852597744941138030943441004084336380906234956093958107424181418048686335349240872174907855902284107666204686914190406980289964875096565330162510407123569648373714463441115106369310165133649888299315361650576042706264344074420024973268927874569284900497036332965117367947717468761774774976773812846846533950415497018153812929479245159493769282027164163306975817445473925268203079718148616127851058041397827184897883081662549189752822194806244352643127636101235140943350237575238015349753981566444578720686936305800791218042725206591415515333939455923772793854882322931264406761028094857616213049015252925468661621156484777956038031117040435127966559677481411700840956451225380169924680752792348808633615032979370319923383726077520095063476623443918900412634949934384308028299606472642022897996288259970415644830428843577556161165519258480610395399548078703666277016092793366689180826747527761674554053362795740610999987478462366165796920061613794639402231564108631821189194643873244412626664105764596595620848887958204429410531988581418849683397389182603237679510422989689279171198408726080705526756332506901672985538392545911970198881274520854255443701760887765146512648672114656997767795839447794899161018953646180431327990526351911842175700984565048217769051148020908730926909906501167014460707566074527189124948659491035675596504302160448071381447161343936639155596194859572259872469310541760718348539961202953752116475944856927317886823422093758915686396198991959975773029932309484840871475215273820330327612003836037983943156350883088646912482465346597127755055203966778595158089679870943344838850885881431692111493264729366740175735266150951193949400088652397240988659202473915547802589975872755178094448089698497265845987751520842962948104837769272447475476172012802256856807531757533175600214426814509979628543159916507250237286069215284091873319150335679014344583261622799318707469855449643413866333324165308682141058179119575764309034282931022500459264768696048108388242495758874417171587973343893735817638937904974661948563333727977452220654149040626433627031667026637131610983251343911685335639573600268530025703182838009579217462685241260626525484301755663349432013801054300264913909732)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [3464767852448278385599648437652521290768304943603977168187903062233274,769333008953827143370911039447602201782103463093522644,18256288239655006581368133509501145,769333008953827143370911594051993946882022138660704475,1687995941473827406753168633185894589485278,51629064268593168044057809719935789877391290743922740593349088,7652036467795238760793194054532603231109725425672464090346640767192725305248742136100299469373462738027598335]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 6287801524037195029670493824027642396280278072033295675050062342625230264610275088333103101660640498283611346598174949065446392559234477406805668089417323418012298035352285157428397490350404173993264670232740776858436254673123811707473849719867077960173183217774189446800739115892905459067302430639777994291794673350280331883972454081833515991812446710719226274861144069539236868608034893714396373052743604108029321326604519307825691662517625614151625579751017442062720062954178575743040570322198261237087026160563075333760558621826183516233233165262245233491589230889193657736388531283621205880860383036786128696709919352717398564449438273644216147696628064915720660989664663283978500855586111045063538841192637477153423556376372807230478048866653637673300893426583431161315740373281228503886344083066478298663447442046262461348221930067413680505044895002576631724608507087077636295073549012207260343646639649626972422402363237730313918407903183154094182145122840127666813870903072831805726526454444819982322098632985565791379033217146474034549217411939015195346601734493675193892085073222498828602066821115001298174167053248019823867740978887838943891883920648555995951034153812112685056452123124606445450767220872182278398105796405501844602809095617938375646444201880676028697358202766732597469972105497658508362506599082945308937375198721472964028607710954485626372589093145862251064077904310707832844527884813237051624521433773471161255298474804102266784762385126615205889532832084186216417791915545888768343677400691500577902966259918420259706954257662753307103683142690355343418161037152092606947075160517674540219254552802954842547545436475961365637724047000644752223614892783262288498187644411089458649666517374005398729730311749618405249749335042373491955271993716959385643273338555638210852633888849844912461648036946776185104111598611030269391551683681095433961707152315373492744197515987963713063502118505164252838983930116401639039177070159339244121394439859602972202595246627151516217983040156355840525881545741837184414080187219300018687157220570544887660505358297349436400806496691024836280361768817497347723415078619598649763943824112072298364367938401406157045536794528793092366565811025843927061038040827520340717135163372955405855884767865226503445120326795797677146967839316296367066641577648867934346059457336209452410720266845576427861261470902814986073583297960776771070660304870326834185022994541567462437423053608016362668257427313703026302154223645050595096345097095833257274822270775746803030779772315484367964857161757043465847828424501260185510280270058286291706349746664716521095754122030270041270164808527413672949903199006155065129664656165573551403049963589674520473519215617662067642937313956273821705425556153460675997458908804)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [93912720819558977462269413995068628147229426635660]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 397 s33 20992 (Replay.Compact.unpack 397 20992 193370761581820459256318316393493305298498554636396007233116259372933410253046182519846788664521724232262158058683800195635972181275731124311701121852912923819185812502815026796924568566529233712466889021574682322543032832691431802071166962446484717023426120400178374867657697805644389739341524604380430025628739568050695432728634772901505379737771941194295615744052655359281804379668329185367924479150107904028769799702153675456889565739855375571763816945213020310727791447868192686270772436565918361813018390858150455617252178999039796234822412475975782840760684768241968089922548515319589748595828642196550876727998210718336248291042402923421324896474883462925302564516257263939297199178138246817440000515823952044574142464222219907740656294526378070002167855790547388652093201231217416906781595712530741833206919030658004070265450498630583716761900789191081270582207539981001729780216961753116345052736406444071598792726978420300451429125250753992829725962875574489931731184755426472608029784865363961668279512287419030106255121888951886146099117529423898563967514432625713540679509097688032725266928108071798008496486125380426121562458869247174952292272093667412445366498782822066222699170441108152510695376778936680227582947217210132071454259990165724822400907455398965741611102720080647557484240694642209084654163702096587557480820234971841142525233891832992017637543069048314957659779381782234131677521987002859204359467670949714790734070276846141608288353872693056185709054418493868904133353342198985165233081217071753065273402401460839511950327100806897346743230677297675378977324119386245031196033296249869255155228794577352605908607135004346318574392053221673939091433142526798479524104762690563236541251884312566629920479141028080781521447706166409118302452140755229759764075994974350845335893207353553069647468643305475263710168731636484408403384221798306284470782229768385469620640522143396101372633418013094277042080367413945086405377601268635158691376369422508752969177406916317542314456716339683365856696970974398160893957337002132828767982208218697446675715073909205083041003876666086368236909251385400462527999651198158953333811953930192)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 238821184051964653067399920793601164007830105963614811595483998831120322920448 := by
  have h := step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))) 21388
  rw [show get s34 21388 = 238821184051964653067399920793601164007830105963614811595483998831120322920448 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have bit10 : assign z 27 = true := by
    have eq : assign z 27 = true ↔ Seen z 26 0 := cell (x:=26) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 126 = false := by
    have eq : assign z 126 = true ↔ Seen z 61 1 := cell (x:=61) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (238821184051964653067399920793601164007830105963614811595483998831120322920448 : Nat).testBit i → i=29 ∨ i=40 ∨ i=53 ∨ i=55 ∨ i=59 ∨ i=65 ∨ i=156 ∨ i=180 ∨ i=182 ∨ i=192 ∨ i=252 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (238821184051964653067399920793601164007830105963614811595483998831120322920448 : Nat) < 2^k := lt_of_lt_of_le (show (238821184051964653067399920793601164007830105963614811595483998831120322920448 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (238821184051964653067399920793601164007830105963614811595483998831120322920448 : Nat).testBit i.val → i.val=29 ∨ i.val=40 ∨ i.val=53 ∨ i.val=55 ∨ i.val=59 ∨ i.val=65 ∨ i.val=156 ∨ i.val=180 ∨ i.val=182 ∨ i.val=192 ∨ i.val=252 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
