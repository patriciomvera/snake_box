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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275109379))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 638797008801739530532833755139))))) (.fork (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 10939949187)))))) (.fork (.fork (.fork (.fork (leaf 58638879653990817760051331) (leaf 1089541)) (.fork (leaf 20341569134595) (leaf 11545744547843))) (.fork (.fork (leaf 20341837570051) (leaf 20342374440963)) (.fork (leaf 77524764762243) (.fork (leaf 108311090339971) (leaf 81923079708803))))) (.fork (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 108311895646339) (leaf 1105927))) (.fork (.fork (leaf 39033266823171) (leaf 39033669476355)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 109410601984131)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 1122313))) (.fork (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404)) (.fork (leaf 84122371432581) (.fork (leaf 92919001325701) (leaf 92919001391241))))) (.fork (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (leaf 41232558546947))) (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 41234571812867) (.fork (leaf 111609893707907) (leaf 111610027925635)))))) (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (leaf 15944059559941))) (.fork (.fork (leaf 24740957921293) (leaf 42333143965709)) (.fork (leaf 42334217707533) (.fork (leaf 24740957888517) (leaf 42334217674757))))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 95117487743109)) (.fork (leaf 112709673787525) (leaf 112711552868493))) (.fork (.fork (leaf 7526974222789667537028) (leaf 7527046286980775231620)) (.fork (leaf 1171471) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 81605370723245044522893318) (leaf 96217938927759)) (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150))) (.fork (.fork (leaf 7600842271574514024582) (leaf 82208726765350394861289480)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849055752) (leaf 88520417992845))))) (.fork (.fork (.fork (leaf 114908697043081) (leaf 114910844559497)) (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080))) (.fork (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)) (.fork (leaf 7674638256168252850312) (.fork (leaf 7674638256168252833928) (leaf 1204243)))))) (.fork (.fork (.fork (.fork (leaf 12645793161219) (leaf 14844816416771)) (.fork (leaf 14844950634499) (leaf 83023128322179))) (.fork (.fork (leaf 85222151577731) (leaf 116008477155459)) (.fork (leaf 85222285795459) (.fork (leaf 98416425328771) (leaf 116008611373187))))) (.fork (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 29138736029715) (leaf 29139004465171))) (.fork (.fork (leaf 46732801122323) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 46732801155093) (leaf 29139004465157)) (.fork (leaf 46732801187861) (leaf 46732801122309))) (.fork (.fork (leaf 117108257235091) (leaf 117108257235077)) (.fork (leaf 6641530511650192507012) (.fork (leaf 7822230220957885309074) (leaf 7822230220957885309060))))) (.fork (.fork (.fork (leaf 1237015) (leaf 30238247673875)) (.fork (leaf 30238650343447) (leaf 47832447000599))) (.fork (.fork (leaf 30238650327059) (leaf 47832447049751)) (.fork (leaf 84023517438318590189256710) (.fork (leaf 87421443301523) (leaf 118208171548823)))))) (.fork (.fork (.fork (.fork (leaf 118208171532435) (leaf 7896026202252887867526)) (.fork (leaf 1253401) (leaf 18143619768341))) (.fork (.fork (leaf 48930482233367) (leaf 48930482233365)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760))))) (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 84122774184073)) (.fork (leaf 119307280507017) (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)))) (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (.fork (leaf 7969822190145161560200) (leaf 1269787)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 32437673631771) (leaf 50029859676187)) (.fork (leaf 32437539397651) (leaf 50031738724379))) (.fork (.fork (leaf 50031738740763) (leaf 102815008776339)) (.fork (leaf 120407194820755) (.fork (leaf 120409073901723) (leaf 6862900449933387776138))))) (.fork (.fork (.fork (leaf 8043492070650799079562) (leaf 8043618171440365453450)) (.fork (leaf 18143888236565) (leaf 15944730714125))) (.fork (.fork (leaf 51129237069845) (leaf 51129237069837)) (.fork (leaf 51131384569883) (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084)))))) (.fork (.fork (.fork (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668)) (.fork (leaf 85837127663781805736230924) (leaf 1302559))) (.fork (.fork (leaf 52229017165851) (leaf 52229017165847)) (.fork (leaf 52228882915351) (.fork (leaf 52228882882575) (leaf 86441664369572614550798358))))) (.fork (.fork (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)) (.fork (leaf 105014166282395) (leaf 105014032031895))) (.fork (.fork (leaf 122606218076311) (leaf 122608365592731)) (.fork (leaf 122608365592727) (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)) (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934))) (.fork (.fork (leaf 1318945) (leaf 35736342749213)) (.fork (leaf 53328528793629) (.fork (leaf 35736342749209) (leaf 35736342749201))))) (.fork (.fork (.fork (leaf 53330676293663) (leaf 35736342732825)) (.fork (leaf 53328528777241) (leaf 35736342732817))) (.fork (.fork (leaf 53328528777233) (leaf 53330676293661)) (.fork (leaf 35736342700049) (.fork (leaf 53328528744465) (leaf 53330676293657)))))) (.fork (.fork (.fork (.fork (leaf 53330676293649) (leaf 88521357598865)) (.fork (leaf 123705863954585) (leaf 123705863954577))) (.fork (.fork (leaf 123705863905425) (leaf 8265006124671624773784)) (.fork (leaf 1335331) (.fork (leaf 21442960056323) (leaf 23641983311875))))) (.fork (.fork (.fork (leaf 23642117529603) (leaf 91820295217283)) (.fork (leaf 94019318472835) (leaf 98417364983939))) (.fork (.fork (leaf 94019452690563) (leaf 98417499201667)) (.fork (leaf 124806046703747) (.fork (leaf 8338730055520019054755) (leaf 1351717)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 29140078338083) (leaf 55528894275619)) (.fork (leaf 29140078338053) (leaf 55528894341157))) (.fork (.fork (leaf 55528894275589) (leaf 88255274378863047984037892)) (.fork (leaf 95119098552483) (.fork (leaf 125905424130211) (leaf 125905692565667))))) (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 125905424130181) (leaf 125905692565637))) (.fork (.fork (leaf 8412526040113556504708) (leaf 1368103)) (.fork (leaf 30239724199971) (.fork (leaf 56628540203047) (leaf 88859811084653856798556166)))))) (.fork (.fork (.fork (.fork (leaf 96218610196643) (leaf 127005338443943)) (.fork (leaf 127005338427555) (leaf 8486322021408760414342))) (.fork (.fork (leaf 8486322024707295297670) (leaf 97318121824421)) (.fork (leaf 128104447402149) (.fork (leaf 128104984289445) (leaf 6789194545579406164104))))) (.fork (.fork (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240)) (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400))) (.fork (.fork (leaf 8560118009301034107016) (leaf 1400875)) (.fork (leaf 25841543503907) (.fork (leaf 32438747504683) (leaf 58827026571307)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 32438613270563) (leaf 58827831877675)) (.fork (leaf 32438747488291) (leaf 58827831894059))) (.fork (.fork (leaf 90068884478223274941366282) (leaf 96218878664867)) (.fork (leaf 102816082665643) (.fork (leaf 129204361732267) (leaf 102815948431523))))) (.fork (.fork (.fork (leaf 129204227498147) (leaf 129205167038635)) (.fork (leaf 102816082649251) (leaf 129205167055019))) (.fork (.fork (leaf 6862972516324592599178) (leaf 8633859947400709554314)) (.fork (leaf 8633913991695816810634) (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042)))))) (.fork (.fork (.fork (.fork (leaf 1417261) (leaf 26941055131685)) (.fork (leaf 24741897609229) (leaf 59926403964965))) (.fork (.fork (leaf 59926403915789) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))))) (.fork (.fork (.fork (leaf 97318390292645) (leaf 97318390292621)) (.fork (leaf 130304007577771) (.fork (leaf 95119232770189) (leaf 103915460059277)))) (.fork (.fork (leaf 130303739125901) (leaf 130304007577741)) (.fork (leaf 103915460010125) (.fork (leaf 130303739076749) (leaf 130304812884109)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)) (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540))) (.fork (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)) (.fork (leaf 1433647) (.fork (leaf 26941189349415) (leaf 61026184060971))))) (.fork (.fork (.fork (leaf 61026184060967) (leaf 25841409253391)) (.fork (leaf 61026049810471) (leaf 61026049810447))) (.fork (.fork (leaf 61026049777679) (leaf 91277957943850287122169894)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015240155307)))))) (.fork (.fork (.fork (.fork (leaf 131403519221931) (leaf 131403519221927)) (.fork (leaf 131404458762415) (leaf 105015105904807))) (.fork (.fork (leaf 131404458746023) (leaf 7010555477762724118670)) (.fork (leaf 8781442908838841073806) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))))) (.fork (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 35737416622125) (leaf 62125695688749))) (.fork (.fork (leaf 35737416622097) (leaf 62126769446959)) (.fork (leaf 62125695688721) (.fork (leaf 35737416605713) (leaf 62126769446957)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62125695672337) (leaf 62126769446929)) (.fork (leaf 91882494582086001678942224) (leaf 97318524526761))) (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 97318524493969) (.fork (leaf 132503030849705) (leaf 132503030849681))))) (.fork (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 132503030800529) (leaf 1466419))) (.fork (.fork (leaf 63225610018867) (leaf 63225878454323)) (.fork (leaf 63225475784739) (.fork (leaf 63225475784723) (leaf 63225878470707)))))) (.fork (.fork (.fork (.fork (leaf 63225610002467) (leaf 63225610002451)) (.fork (leaf 63225878437923) (leaf 133603213598883))) (.fork (.fork (leaf 133603213598867) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))))) (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (.fork (leaf 1515577) (leaf 35737953558581)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 31339772813337) (leaf 66524279136309)) (.fork (leaf 35737953558553) (leaf 66524816023607))) (.fork (.fork (leaf 66524279136281) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 66524279119897) (leaf 66524816023577))))) (.fork (.fork (.fork (leaf 136901614182553) (leaf 9150449853405433594024)) (.fork (leaf 9150449853405433594008) (leaf 94902964506261946789871642))) (.fork (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)) (.fork (leaf 94905178124558541550600218) (.fork (leaf 94905178115550791936065562) (leaf 94905178124557991190806554)))))) (.fork (.fork (.fork (.fork (leaf 105016045559963) (leaf 103916399648923)) (.fork (leaf 103916399583387) (leaf 105015911276715))) (.fork (.fork (leaf 105015911211163) (leaf 102816351084699)) (.fork (leaf 7010609527555859234970) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082))))) (.fork (.fork (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)) (.fork (leaf 9224227823600260169882) (leaf 1548349))) (.fork (.fork (leaf 35738222026805) (leaf 35738222026797)) (.fork (leaf 35738222026781) (.fork (leaf 33539064504365) (leaf 33539064504349)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 33539064438813) (leaf 35738221977645)) (.fork (leaf 35738221977629) (leaf 35738221912093))) (.fork (.fork (leaf 33538661785629) (leaf 139100906021037)) (.fork (leaf 7084401006900703232156) (.fork (leaf 1564735) (leaf 35738356244535))))) (.fork (.fork (.fork (leaf 35738356244527) (leaf 35738356244511)) (.fork (leaf 69823350956091) (leaf 35738356211759))) (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))))) (.fork (.fork (.fork (.fork (leaf 34638576148527) (leaf 34638576148511)) (.fork (leaf 69823216705591) (leaf 34638576082975))) (.fork (.fork (leaf 69823216705567) (leaf 69823216672815)) (.fork (leaf 69823216672799) (.fork (leaf 69823216607263) (leaf 105015911243935))))) (.fork (.fork (.fork (leaf 140200551866527) (leaf 140200551768223)) (.fork (leaf 9371810785588751548590) (.fork (leaf 9371810785588751548574) (leaf 9371810785588483047582)))) (.fork (.fork (leaf 35738222010417) (leaf 35738222010401)) (.fork (leaf 70922862567481) (.fork (leaf 35738221944865) (leaf 70922862567473)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)) (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160))) (.fork (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)) (.fork (leaf 1613893) (.fork (leaf 97926681079912863791333380) (leaf 125908377215173))))) (.fork (.fork (.fork (leaf 117111478853765) (leaf 125908377247941)) (.fork (leaf 125908377182341) (leaf 8412670172896167502018))) (.fork (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)) (.fork (leaf 70) (.fork (leaf 198) (leaf 4899528711)))))) (.fork (.fork (.fork (.fork (leaf 6912860231) (leaf 6912925767)) (.fork (leaf 5839052807) (leaf 6912794631))) (.fork (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)) (.fork (leaf 14430052551) (.fork (leaf 15503794375) (leaf 13490512007))))) (.fork (.fork (.fork (leaf 14430101703) (leaf 15503843527)) (.fork (leaf 15503909063) (leaf 14430036103))) (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 1646665) (.fork (leaf 48933166964805) (leaf 57729259987013)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 40136939708425) (leaf 48933703852103)) (.fork (leaf 57729796874311) (leaf 57730333745223))) (.fork (.fork (leaf 48933166964745) (leaf 57729259986953)) (.fork (leaf 114912455614661) (.fork (leaf 119310502125765) (leaf 128106595147973))))) (.fork (.fork (.fork (leaf 110514274869385) (leaf 128107132035271)) (.fork (leaf 114912455614601) (leaf 8560262142083443753096))) (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 6107521035) (.fork (leaf 817072465783336024931681452042) (leaf 13893214411)))))) (.fork (.fork (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (leaf 15772278987))) (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (.fork (leaf 70730204155725631133859978) (leaf 1679437))))) (.fork (.fork (.fork (leaf 42336231399437) (leaf 59929625469003)) (.fork (leaf 59928551710733) (leaf 114912724082885))) (.fork (.fork (leaf 121510062301387) (leaf 130306155323595)) (.fork (leaf 114912724082829) (.fork (leaf 130305886871749) (leaf 112713566560397)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 121509793849485) (leaf 1695823)) (.fork (leaf 44535523139655) (leaf 52232104534087))) (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 114912858300615) (.fork (leaf 122609439695047) (leaf 131405532717255))))) (.fork (.fork (.fork (leaf 113813078204559) (leaf 1712209)) (.fork (leaf 53331750395977) (leaf 62127843418185))) (.fork (.fork (leaf 44535388905489) (leaf 62128917192781)) (.fork (leaf 62127843418129) (.fork (leaf 62128917192777) (leaf 62128917192721)))))) (.fork (.fork (.fork (.fork (leaf 123709085556881) (leaf 132505178579089)) (.fork (leaf 123709085524113) (leaf 132505178546321))) (.fork (.fork (leaf 132506252353681) (leaf 8855446076609906966728)) (.fork (leaf 8855378520966094717072) (.fork (leaf 1728595) (leaf 133605092925651))))) (.fork (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605361377491) (leaf 133605092909203))) (.fork (.fork (leaf 133605361344659) (leaf 1744981)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 9003002018649834406084)) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036))) (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)) (.fork (leaf 9003002018649834291348) (.fork (leaf 1761367) (leaf 52232775721031))))) (.fork (.fork (.fork (leaf 48934106488855) (leaf 52232641372183)) (.fork (leaf 135804250415303) (leaf 118211661586583))) (.fork (.fork (leaf 135804116066455) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (.fork (leaf 66526426882133) (leaf 66526963769431)))))) (.fork (.fork (.fork (.fork (leaf 53332287348761) (leaf 66526426882073)) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (.fork (leaf 66526426865737) (leaf 66526426865689)) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369))))) (.fork (.fork (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)) (.fork (leaf 103972048106303450790821912) (.fork (leaf 123709622509781) (leaf 136903762043093)))) (.fork (.fork (leaf 119311441764505) (leaf 123709622509721)) (.fork (leaf 136903762043033) (.fork (leaf 123709622493385) (leaf 123709622493337)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (leaf 123709622395033))) (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 9150593986187843240136) (.fork (leaf 8265118743802991411352) (leaf 1794139))))) (.fork (.fork (.fork (leaf 52233044189259) (leaf 67626341195851)) (.fork (leaf 52232909840411) (leaf 122610379350219))) (.fork (.fork (leaf 121510733439179) (leaf 121510733373595)) (.fork (leaf 122610245001371) (.fork (leaf 120410684874907) (leaf 138003407790235)))))) (.fork (.fork (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 53332555816989) (leaf 53332555767885))) (.fork (.fork (leaf 53332555767837) (leaf 53332555702301)) (.fork (leaf 139103322218715) (.fork (leaf 139103053766869) (leaf 139103322218709))))) (.fork (.fork (.fork (leaf 139103322218701) (leaf 139103053717709)) (.fork (leaf 8265136760400524181660) (leaf 1826911))) (.fork (.fork (leaf 69825498701915) (leaf 69825498701911)) (.fork (leaf 69825498701855) (.fork (leaf 105784551419033653416149022) (leaf 105785658223678075989245982)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123710025195679) (leaf 123710025162911)) (.fork (leaf 140202833862815) (leaf 140202699612375))) (.fork (.fork (leaf 122610245099679) (leaf 140202699612319)) (.fork (leaf 140202699579551) (.fork (leaf 9371954918371161194702) (leaf 9371954918370892693662))))) (.fork (.fork (.fork (leaf 1843297) (leaf 53332690018337)) (.fork (leaf 53332555800657) (leaf 106390194929471084095537184))) (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (.fork (leaf 123710025212113) (leaf 123710025179345)))))) (.fork (.fork (.fork (.fork (leaf 141302345490641) (leaf 123709890961617)) (.fork (leaf 141302345474257) (leaf 141302345474209))) (.fork (.fork (leaf 141302345441489) (leaf 8302034753247350751392)) (.fork (leaf 63229100073059) (.fork (leaf 133606166798563) (leaf 133606435234019))))) (.fork (.fork (.fork (leaf 133606032564387) (leaf 133606435250403)) (.fork (leaf 8634112179769926238370) (leaf 1876069))) (.fork (.fork (leaf 57731139264549) (leaf 59930430971941)) (.fork (leaf 57731139018789) (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 107598678076771388835266596) (leaf 128108474179749)) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))) (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (.fork (leaf 9003074085041038983332) (leaf 1892455))))) (.fork (.fork (.fork (leaf 61029942616135) (leaf 65427989127239)) (.fork (leaf 57731273252903) (leaf 65428391780423))) (.fork (.fork (leaf 61029808136231) (leaf 131407277777095)) (.fork (leaf 128108608413863) (.fork (leaf 131407143526599) (leaf 135805726941383)))))) (.fork (.fork (.fork (.fork (leaf 131407143297191) (leaf 135805189808295)) (.fork (leaf 9076870068535266394278) (leaf 1908841))) (.fork (.fork (leaf 62129454243941) (leaf 66527500755045)) (.fork (leaf 66528037642343) (.fork (leaf 66528037642341) (leaf 62129454227529))))) (.fork (.fork (.fork (leaf 66527500738633) (leaf 66528037642313)) (.fork (leaf 108807456308923179341512744) (leaf 108807751456828358694338600))) (.fork (.fork (leaf 132506789404901) (leaf 136904835916005)) (.fork (leaf 128108608659625) (.fork (leaf 132506789404841) (leaf 136904835915945)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899593) (leaf 136904835899561))) (.fork (.fork (leaf 128108474212521) (leaf 132506789159081)) (.fork (leaf 136904835670185) (.fork (leaf 9150666052579048063176) (leaf 9150666052579048063144))))) (.fork (.fork (.fork (leaf 9150634525732254580904) (leaf 9150666052579047833768)) (.fork (leaf 9150666052578913616040) (leaf 1925227))) (.fork (.fork (leaf 61030211084363) (leaf 59930564976683)) (.fork (leaf 61030076604459) (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)))))) (.fork (.fork (.fork (.fork (leaf 130307900137643) (leaf 131407411962059)) (.fork (leaf 131407411765419) (leaf 129207851638955))) (.fork (.fork (leaf 138004481532075) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (.fork (leaf 62129722712165) (leaf 62129722712109))))) (.fork (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 62129722466349) (.fork (leaf 139104127639781) (leaf 139104127639725)))) (.fork (.fork (leaf 139104396091621) (leaf 139104396091597)) (.fork (leaf 139104396091565) (.fork (leaf 139104127590605) (leaf 139104127590573)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139104127393965) (leaf 8855504637150434525356)) (.fork (leaf 1957999) (leaf 62129856929895))) (.fork (.fork (leaf 69826572574827) (leaf 62129856929839)) (.fork (leaf 69826572574823) (.fork (leaf 69826572574767) (leaf 69826438291503))))) (.fork (.fork (.fork (leaf 110620845065368920025317422) (leaf 110621361574202983892762670)) (.fork (leaf 132507192090799) (leaf 132507192058031))) (.fork (.fork (leaf 131407411994799) (leaf 140203773485231)) (.fork (leaf 140203773452463) (.fork (leaf 9372026984762366017742) (leaf 9372026984762365821102)))))) (.fork (.fork (.fork (.fork (leaf 9372026984762097385646) (leaf 1974385)) (.fork (leaf 62129856913457) (leaf 70926084186161))) (.fork (.fork (leaf 70926084153393) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))))) (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 141303419314385)) (.fork (leaf 141303419117745) (leaf 8892402629997261095088))) (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (.fork (leaf 8255348851) (leaf 7852679267)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (leaf 7986896979))) (.fork (.fork (leaf 7986896947) (leaf 8255332403)) (.fork (leaf 7718330419) (.fork (leaf 7718199347) (leaf 16577896691))))) (.fork (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (leaf 16443662515))) (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (.fork (leaf 16577880243) (leaf 16846315747)))))) (.fork (.fork (.fork (.fork (leaf 16846315731) (leaf 16846315699)) (.fork (leaf 16309313747) (leaf 16309313715))) (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 2007157) (.fork (leaf 66528306159717) (leaf 66528306159701))))) (.fork (.fork (.fork (leaf 66528306159669) (leaf 64329148571701)) (.fork (leaf 64329148440629) (leaf 139104933028083))) (.fork (.fork (leaf 136905641320677) (leaf 136905641320661)) (.fork (leaf 139104664576229) (.fork (leaf 139104664576213) (leaf 134706483732693)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 69827109511283)) (.fork (leaf 66528440377447) (leaf 66528440377431))) (.fork (.fork (leaf 66528440377399) (leaf 69826975260775)) (.fork (leaf 69826975260759) (.fork (leaf 69826975260727) (leaf 65428660215863))))) (.fork (.fork (.fork (leaf 65428660084791) (leaf 140204444672243)) (.fork (leaf 136905775538407) (leaf 136905775538391))) (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 9372063017957162926262) (.fork (leaf 2039929) (leaf 113643749955258445950943320)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))) (.fork (.fork (leaf 113643749955257345633878072) (leaf 141303956300009)) (.fork (leaf 141303956299993) (.fork (leaf 141303956185273) (leaf 141303956054201))))) (.fork (.fork (.fork (leaf 9187586568371679461560) (leaf 2056315)) (.fork (leaf 69827243696235) (leaf 69827243696219))) (.fork (.fork (leaf 69827243696187) (leaf 67627683504187)) (.fork (leaf 67627683373115) (.fork (leaf 140204713140467) (leaf 139105067229419)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 140204578857195) (leaf 140204578857179))) (.fork (.fork (leaf 140204578857147) (leaf 138005018665147)) (.fork (leaf 141304224768237) (.fork (leaf 141304224719069) (leaf 141304224719037))))) (.fork (.fork (.fork (leaf 141304224653533) (leaf 141304224653501)) (.fork (leaf 141304224522429) (leaf 9335178535360133824700))) (.fork (.fork (leaf 2089087) (leaf 115457138711704186634747998)) (.fork (leaf 115457138711704186634747966) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)))))) (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718)) (.fork (leaf 9408965512754617893054) (leaf 2105473))) (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023808577) (.fork (leaf 70927023743073) (leaf 70927023743041))))) (.fork (.fork (.fork (leaf 70927023611969) (leaf 70926621089889)) (.fork (leaf 70926621089857) (.fork (leaf 70926620958785) (leaf 70926084087873)))) (.fork (.fork (leaf 141304359002361) (leaf 141304359002353)) (.fork (leaf 141304359002337) (.fork (leaf 141304358969585) (leaf 141304358969569)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141304358904033) (leaf 141304224751857)) (.fork (leaf 141304224751841) (leaf 141304224686305))) (.fork (.fork (leaf 141303956250849) (leaf 9482770504547611443392)) (.fork (leaf 3162371) (.fork (leaf 3187075) (leaf 3195139))))) (.fork (.fork (.fork (leaf 3219847) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3260675))) (.fork (.fork (leaf 3285391) (leaf 3293443)) (.fork (leaf 3326211) (.fork (leaf 3350935) (leaf 3416479)))))) (.fork (.fork (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3514795) (leaf 3547567))) (.fork (.fork (leaf 3383707) (leaf 3178761)) (.fork (leaf 3326217) (.fork (leaf 3211535) (leaf 3244303))))) (.fork (.fork (.fork (leaf 3326223) (leaf 3457297)) (.fork (leaf 3211543) (leaf 3227927))) (.fork (.fork (leaf 3277079) (leaf 3293463)) (.fork (leaf 3326231) (.fork (leaf 3424537) (leaf 3490073)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3391773) (leaf 3440925)) (.fork (leaf 3490077) (leaf 3522845))) (.fork (.fork (leaf 3359007) (leaf 3490079)) (.fork (leaf 3522847) (.fork (leaf 3178789) (leaf 3195173))))) (.fork (.fork (.fork (leaf 3326245) (leaf 3211559)) (.fork (leaf 3227943) (leaf 3260711))) (.fork (.fork (leaf 3309863) (leaf 3326247)) (.fork (leaf 3195179) (.fork (leaf 3244331) (leaf 3326251)))))) (.fork (.fork (.fork (.fork (leaf 3391789) (leaf 3457325)) (.fork (leaf 3359023) (leaf 3408175))) (.fork (.fork (leaf 3457327) (leaf 3326257)) (.fork (leaf 3375413) (.fork (leaf 3391797) (leaf 3424565))))) (.fork (.fork (.fork (leaf 3473717) (leaf 3506485)) (.fork (leaf 3522869) (leaf 3359031))) (.fork (.fork (leaf 3408183) (leaf 3424567)) (.fork (leaf 3506487) (.fork (leaf 3522871) (leaf 3359035)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3391803) (leaf 3440955)) (.fork (leaf 3350935) (leaf 3375425))) (.fork (.fork (leaf 3408193) (leaf 3440961)) (.fork (leaf 3473729) (.fork (leaf 3506497) (leaf 3522881))))) (.fork (.fork (.fork (leaf 3547567) (leaf 3342661)) (.fork (leaf 3162439) (leaf 3211591))) (.fork (.fork (leaf 3227975) (leaf 3260743)) (.fork (leaf 3293511) (.fork (leaf 3342663) (leaf 3162443)))))) (.fork (.fork (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3260747) (leaf 3342667))) (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3490133) (.fork (leaf 3539285) (leaf 3178841))))) (.fork (.fork (.fork (leaf 3227993) (leaf 3277145)) (.fork (leaf 3211615) (leaf 3244383))) (.fork (.fork (leaf 3277151) (leaf 3293535)) (.fork (leaf 3318163) (.fork (leaf 3342687) (leaf 3375457)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3440993) (leaf 3490145)) (.fork (leaf 3514795) (leaf 3391845))) (.fork (.fork (leaf 3457381) (leaf 3178857)) (.fork (leaf 3309929) (.fork (leaf 3342697) (leaf 3457387))))) (.fork (.fork (.fork (leaf 3211631) (leaf 3244399)) (.fork (leaf 3260783) (leaf 3285391))) (.fork (.fork (leaf 3309935) (leaf 3342703)) (.fork (leaf 3375473) (.fork (leaf 3441009) (leaf 3457393)))))) (.fork (.fork (.fork (.fork (leaf 3482023) (leaf 3252619)) (.fork (leaf 3375481) (leaf 3408249))) (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3473785) (.fork (leaf 3506553) (leaf 3539321))))) (.fork (.fork (.fork (leaf 3187075) (leaf 3219847)) (.fork (leaf 3416479) (.fork (leaf 3359103) (leaf 3383707)))) (.fork (.fork (leaf 3408255) (leaf 3441023)) (.fork (leaf 3473791) (.fork (leaf 3506559) (leaf 3539327)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 90119) (leaf 1138695))) (.fork (.fork (leaf 1105931) (leaf 1138823)) (.fork (leaf 9663807495) (.fork (leaf 9664782352) (leaf 10200743943))))) (.fork (.fork (.fork (leaf 10201653272) (leaf 10603446279)) (.fork (leaf 10604306462) (leaf 11274616839))) (.fork (.fork (leaf 11275395112) (leaf 11543085063)) (.fork (leaf 11543830572) (.fork (leaf 11677319175) (leaf 11678048302)))))) (.fork (.fork (.fork (.fork (leaf 1695751) (leaf 1105999)) (.fork (leaf 1695879) (leaf 14227767303))) (.fork (.fork (leaf 14228185172) (leaf 15033171975)) (.fork (leaf 15033491552) (.fork (leaf 15301640199) (leaf 15301927012))))) (.fork (.fork (.fork (leaf 16107044871) (leaf 16107233392)) (.fork (leaf 16643981319) (leaf 16644104312))) (.fork (.fork (leaf 17046683655) (leaf 17046757502)) (.fork (leaf 9664815120) (.fork (leaf 10200743947) (leaf 10201686040)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 10604339230) (leaf 11274616843)) (.fork (leaf 11275427880) (leaf 11543085067))) (.fork (.fork (leaf 11543863340) (leaf 11678081070)) (.fork (leaf 647179) (.fork (leaf 1695755) (leaf 1138767))))) (.fork (.fork (.fork (leaf 1695883) (leaf 14227767307)) (.fork (leaf 14228217940) (leaf 15033171979))) (.fork (.fork (leaf 15033524320) (leaf 15301640203)) (.fork (leaf 15301959780) (.fork (leaf 16107044875) (leaf 16107266160)))))) (.fork (.fork (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 17046683659) (leaf 17046790270))) (.fork (.fork (leaf 83572547584016) (leaf 86871082516496)) (.fork (leaf 92368640737296) (.fork (leaf 94567664025616) (leaf 95667175669776))))) (.fork (.fork (.fork (leaf 13892714512) (leaf 116557896908816)) (.fork (leaf 123154966773776) (.fork (leaf 125353990062096) (leaf 131951059927056)))) (.fork (.fork (leaf 136349106503696) (leaf 139647641436176)) (.fork (leaf 86871619387416) (.fork (leaf 92369177608216) (leaf 94568200896536)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 95667712540696) (leaf 10201194520)) (.fork (leaf 13892780056) (leaf 116558433779736))) (.fork (.fork (leaf 123155503644696) (leaf 125354526933016)) (.fork (leaf 131951596797976) (.fork (leaf 136349643374616) (leaf 139648178307096))))) (.fork (.fork (.fork (leaf 92369580261406) (leaf 94568603549726)) (.fork (leaf 95668115193886) (leaf 10603847710))) (.fork (.fork (leaf 13892829214) (leaf 116558836432926)) (.fork (leaf 123155906297886) (.fork (leaf 125354929586206) (leaf 131951999451166)))))) (.fork (.fork (.fork (.fork (leaf 136350046027806) (leaf 139648580960286)) (.fork (leaf 94569274638376) (leaf 95668786282536))) (.fork (.fork (leaf 11274936360) (leaf 13892911144)) (.fork (leaf 116559507521576) (.fork (leaf 123156577386536) (leaf 125355600674856))))) (.fork (.fork (.fork (leaf 131952670539816) (leaf 136350717116456)) (.fork (leaf 139649252048936) (leaf 95669054717996))) (.fork (.fork (leaf 11543371820) (leaf 13892943916)) (.fork (leaf 123156845821996) (.fork (leaf 125355869110316) (leaf 131952938975276)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136350985551916) (leaf 139649520484396)) (.fork (leaf 11677589550) (leaf 13892960302))) (.fork (.fork (leaf 116559910174766) (leaf 123156980039726)) (.fork (leaf 125356003328046) (.fork (leaf 131953073193006) (leaf 136351119769646))))) (.fork (.fork (.fork (leaf 139649654702126) (leaf 14227767375)) (.fork (leaf 14228774996) (leaf 15033172047))) (.fork (.fork (leaf 15034081376) (leaf 15301640271)) (.fork (leaf 15302516836) (.fork (leaf 16107044943) (leaf 16107823216)))))) (.fork (.fork (.fork (.fork (leaf 16643981391) (leaf 16644694136)) (.fork (leaf 17046683727) (leaf 17047347326))) (.fork (.fork (leaf 123159530176596) (leaf 125358553464916)) (.fork (leaf 131955623329876) (.fork (leaf 136353669906516) (leaf 139652204838996))))) (.fork (.fork (.fork (leaf 125359358771296) (leaf 131956428636256)) (.fork (leaf 136354475212896) (.fork (leaf 139653010145376) (leaf 131956697071716)))) (.fork (.fork (leaf 136354743648356) (leaf 139653278580836)) (.fork (leaf 136355548954736) (.fork (leaf 139654083887216) (leaf 139654620758136)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.upC 0 0 [4, 8] (by decide)),⟨(m.upC 0 0 [4, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩,⟨(m.upC 1 0 [0, 3, 17] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 5] (by decide)),⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.sepC 2 (by decide))⟩⟩,⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩,⟨⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 11] (by decide)),⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 13] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [7, 13, 37] (by decide))⟩,⟨(m.upC 5 0 [7, 21, 37] (by decide)),⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [1, 21, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩⟩,⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩,⟨(m.sepC 6 (by decide)),⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [6, 5, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 7 1 [5, 3, 39] (by decide)),(m.upC 7 1 [3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),⟨(m.upC 8 1 [10, 0, 24] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 13, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 25] (by decide)),⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [13, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [13, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),⟨(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)),(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 0 [11, 14, 26] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [8, 14, 26] (by decide)),(m.upC 10 0 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [8, 14, 42] (by decide)),(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))⟩,⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 9, 15] (by decide))⟩⟩,⟨⟨(m.upC 11 0 [10, 15, 43] (by decide)),(m.upC 11 0 [9, 15, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 3] (by decide))⟩,⟨(m.upC 11 1 [10, 3, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 14, 44] (by decide))⟩,⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩,⟨(m.upC 13 0 [12, 15, 9] (by decide)),(m.upC 13 0 [12, 9, 5] (by decide))⟩⟩,⟨⟨(m.upC 13 0 [12, 9, 45] (by decide)),(m.upC 13 0 [12, 5, 45] (by decide))⟩,⟨(m.upC 13 0 [12, 29, 45] (by decide)),⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩,⟨⟨(m.upC 14 0 [15, 12, 46] (by decide)),(m.upC 14 0 [15, 10, 46] (by decide))⟩,⟨(m.upC 14 0 [12, 10, 46] (by decide)),⟨(m.upC 14 0 [10, 6, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 12, 30] (by decide)),(m.upC 14 1 [12, 10, 30] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [12, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [10, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 47] (by decide)),⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 7, 47] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 31] (by decide)),⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))⟩,⟨(m.sepC 16 (by decide)),⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 24, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 24, 0] (by decide))⟩,⟨(m.upC 16 1 [20, 0, 48] (by decide)),⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [21, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 21] (by decide)),⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 21, 1] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.upC 18 0 [16, 22, 26] (by decide)),⟨(m.upC 18 0 [22, 26, 50] (by decide)),(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 50] (by decide)),(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩⟩,⟨⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)),(m.upC 19 1 [18, 17, 23] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 51] (by decide)),⟨(m.upC 19 1 [17, 23, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [21, 22, 16] (by decide)),⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 22, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩,⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 28] (by decide)),⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 16, 52] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)),⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 23, 17] (by decide))⟩,⟨(m.upC 21 0 [20, 17, 5] (by decide)),(m.upC 21 0 [20, 17, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 0 [17, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [20, 23, 17] (by decide)),(m.upC 21 1 [20, 23, 5] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 53] (by decide)),⟨(m.upC 21 1 [20, 17, 5] (by decide)),(m.upC 21 1 [20, 29, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [20, 5, 53] (by decide)),(m.upC 21 1 [23, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [17, 29, 5] (by decide)),⟨(m.upC 21 1 [17, 5, 53] (by decide)),(m.upC 21 1 [29, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),⟨(m.upC 22 0 [23, 20, 18] (by decide)),(m.upC 22 0 [23, 20, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 0 [23, 18, 54] (by decide)),(m.upC 22 0 [20, 18, 6] (by decide))⟩,⟨(m.upC 22 0 [20, 18, 54] (by decide)),(m.upC 22 0 [20, 6, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 0 [18, 6, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.upC 22 1 [23, 18, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 30, 54] (by decide)),(m.upC 22 1 [20, 18, 30] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 7, 55] (by decide)),⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 0 [21, 31, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩,⟨(m.lowC 23 0 [22, 21, 19, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 7] (by decide)),⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 26, 56] (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 16, 56] (by decide)),⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 0 [26, 16, 56] (by decide)),(m.upC 24 0 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)),⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 25, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 27 0 [26, 25, 11] (by decide)),(m.upC 27 0 [26, 25, 59] (by decide))⟩,⟨(m.upC 27 0 [26, 31, 11] (by decide)),(m.upC 27 0 [26, 31, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [26, 11, 59] (by decide)),(m.upC 27 0 [25, 31, 11] (by decide))⟩,⟨(m.upC 27 0 [25, 31, 59] (by decide)),⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))⟩,⟨(m.lowC 27 1 [26, 25, 31, 11, 59] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 28 1 [29, 30, 12] (by decide)),(m.upC 28 1 [29, 24, 12] (by decide))⟩,⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.upC 28 1 [30, 24, 20] (by decide))⟩⟩,⟨⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.upC 28 1 [24, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 31, 25] (by decide)),(m.upC 29 0 [28, 31, 21] (by decide))⟩,⟨(m.upC 29 0 [28, 31, 13] (by decide)),⟨(m.upC 29 0 [28, 25, 21] (by decide)),(m.upC 29 0 [28, 25, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 0 [31, 25, 21] (by decide))⟩,⟨(m.upC 29 0 [31, 25, 13] (by decide)),(m.upC 29 0 [31, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [25, 21, 13] (by decide)),(m.upC 29 1 [28, 21, 61] (by decide))⟩,⟨(m.lowC 29 1 [28, 31, 25, 21, 13] (by decide)),⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 26, 22] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 26, 14] (by decide)),(m.upC 30 0 [31, 26, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 14] (by decide)),⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 0 [28, 26, 22] (by decide)),(m.upC 30 0 [28, 26, 14] (by decide))⟩,⟨(m.upC 30 0 [28, 26, 62] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [26, 14, 62] (by decide)),⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩,⟨(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide)),⟨(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide)),(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 31 0 [29, 27, 23] (by decide)),(m.upC 31 0 [29, 27, 15] (by decide))⟩,⟨(m.upC 31 0 [29, 27, 63] (by decide)),⟨(m.upC 31 0 [29, 23, 15] (by decide)),(m.upC 31 0 [29, 23, 63] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩,⟨(m.sepC 33 (by decide)),⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 0 [38, 50] (by decide)),(m.upC 34 0 [42, 50] (by decide))⟩,⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩,⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.sepC 35 (by decide)),⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 35 0 [34, 33, 3] (by decide)),(m.upC 35 0 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 43, 3] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩,⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.upC 36 0 [44, 4] (by decide)),⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 53, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 5] (by decide)),⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.sepC 38 (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.upC 38 1 [39, 36, 34] (by decide)),⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.upC 39 0 [37, 35, 47] (by decide)),(m.upC 39 0 [37, 35, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [37, 35, 7] (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [37, 55, 7] (by decide)),⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),⟨(m.sepC 40 (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.sepC 41 (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 41 1 [43, 45, 33] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 59] (by decide)),⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)),⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.sepC 44 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [46, 36, 60] (by decide))⟩,⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [46, 36, 12] (by decide)),⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.upC 44 1 [36, 60, 12] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 13] (by decide)),(m.upC 45 0 [47, 41, 37] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 61] (by decide)),⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 43, 15] (by decide))⟩,⟨(m.upC 47 0 [45, 43, 39] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),⟨(m.upC 47 1 [46, 45, 39] (by decide)),(m.upC 47 1 [46, 43, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 47 1 [46, 39, 63] (by decide)),(m.upC 47 1 [45, 43, 39] (by decide))⟩,⟨(m.upC 47 1 [45, 39, 63] (by decide)),(m.upC 47 1 [45, 63, 15] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩,⟨⟨(m.upC 49 0 [48, 51, 17] (by decide)),(m.upC 49 0 [51, 53, 17] (by decide))⟩,⟨(m.upC 49 0 [51, 33, 17] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [51, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 58, 34] (by decide))⟩,⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 0 [54, 58, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 49, 55] (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 55, 59] (by decide)),⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩,⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 19] (by decide)),⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [59, 35, 19] (by decide)),⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩⟩,⟨⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 0 [54, 36, 20] (by decide)),⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),⟨(m.upC 53 0 [52, 55, 49] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 37, 21] (by decide)),⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 21] (by decide)),⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 50] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [52, 50, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩,⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.upC 55 0 [53, 63, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [51, 63, 39] (by decide))⟩,⟨(m.upC 55 1 [63, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩,⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 24] (by decide)),⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.sepC 57 (by decide)),⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide)),⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [58, 63, 51] (by decide))⟩,⟨(m.upC 59 1 [58, 63, 43] (by decide)),⟨(m.upC 59 1 [63, 51, 27] (by decide)),(m.upC 59 1 [63, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 44, 28] (by decide)),⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩,⟨(m.upC 61 1 [60, 63, 53] (by decide)),⟨(m.upC 61 1 [63, 57, 45] (by decide)),(m.upC 61 1 [63, 57, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 61 1 [63, 53, 45] (by decide)),(m.upC 61 1 [63, 53, 29] (by decide))⟩,⟨(m.upC 61 1 [63, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 31] (by decide)),⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 31] (by decide)),⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 1 [62, 61, 59] (by decide)),(m.upC 63 1 [62, 61, 55] (by decide))⟩,⟨(m.upC 63 1 [62, 61, 47] (by decide)),⟨(m.upC 63 1 [62, 59, 55] (by decide)),(m.upC 63 1 [62, 59, 47] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 63 1 [62, 55, 47] (by decide)),(m.upC 63 1 [61, 59, 55] (by decide))⟩,⟨(m.upC 63 1 [61, 59, 47] (by decide)),(m.upC 63 1 [61, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [59, 55, 47] (by decide)),(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩⟩,⟨⟨(m.conC 3 (by decide)),(m.bitC 0 4 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 3 0 (by decide))⟩,⟨(m.bitC 3 5 (by decide)),⟨(m.bitC 6 1 (by decide)),(m.bitC 6 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 6 5 (by decide)),(m.bitC 7 3 (by decide))⟩,⟨(m.bitC 10 1 (by decide)),(m.bitC 10 2 (by decide))⟩⟩,⟨⟨(m.bitC 10 3 (by decide)),(m.bitC 10 4 (by decide))⟩,⟨(m.bitC 10 5 (by decide)),⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 13 1 (by decide)),(m.bitC 13 2 (by decide))⟩,⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩⟩,⟨⟨(m.bitC 14 0 (by decide)),(m.bitC 14 4 (by decide))⟩,⟨(m.bitC 14 5 (by decide)),⟨(m.bitC 17 0 (by decide)),(m.bitC 17 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 17 5 (by decide)),(m.bitC 18 1 (by decide))⟩,⟨(m.bitC 18 2 (by decide)),(m.bitC 18 3 (by decide))⟩⟩,⟨⟨(m.bitC 18 4 (by decide)),(m.bitC 18 5 (by decide))⟩,⟨(m.bitC 20 1 (by decide)),⟨(m.bitC 20 2 (by decide)),(m.bitC 20 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 21 1 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 22 0 (by decide)),(m.bitC 22 1 (by decide))⟩⟩,⟨⟨(m.bitC 22 3 (by decide)),(m.bitC 23 5 (by decide))⟩,⟨(m.bitC 25 0 (by decide)),⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩,⟨(m.bitC 25 5 (by decide)),(m.bitC 26 0 (by decide))⟩⟩,⟨⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩,⟨(m.bitC 26 4 (by decide)),⟨(m.bitC 26 5 (by decide)),(m.bitC 28 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩⟩,⟨⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩,⟨(m.bitC 31 3 (by decide)),⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 11 (by decide)),(m.bitC 33 5 (by decide))⟩,⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩,⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩,⟨(m.bitC 34 4 (by decide)),⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 3 (by decide)),(m.bitC 36 5 (by decide))⟩⟩,⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 41 4 (by decide)),⟨(m.bitC 41 5 (by decide)),(m.bitC 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 43 2 (by decide)),(m.bitC 43 3 (by decide))⟩,⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩⟩,⟨⟨(m.bitC 46 3 (by decide)),(m.bitC 46 4 (by decide))⟩,⟨(m.conC 4 (by decide)),⟨(m.bitC 46 5 (by decide)),(m.bitC 47 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩⟩,⟨⟨(m.bitC 49 3 (by decide)),(m.bitC 51 0 (by decide))⟩,⟨(m.bitC 51 4 (by decide)),⟨(m.bitC 51 5 (by decide)),(m.bitC 52 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩,⟨(m.bitC 54 3 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨⟨(m.bitC 54 4 (by decide)),(m.bitC 54 5 (by decide))⟩,⟨(m.bitC 55 0 (by decide)),⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 9 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩,⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 3 (by decide)),⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.conC 7 (by decide)),⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩⟩,⟨⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩,⟨(m.bitC 62 3 (by decide)),⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 0 4 0 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩,⟨(m.pairC 2 0 7 0 (by decide)),⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩,⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 19 0 (by decide)),(m.pairC 2 0 21 0 (by decide))⟩,⟨(m.pairC 2 1 21 0 (by decide)),⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 38 1 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩,⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩,⟨(m.pairC 2 1 47 0 (by decide)),⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩,⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 1 7 0 (by decide)),⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 19 0 (by decide))⟩,⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩,⟨(m.pairC 4 0 38 0 (by decide)),⟨(m.pairC 4 0 38 1 (by decide)),(m.pairC 4 1 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩,⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩,⟨(m.pairC 4 1 49 0 (by decide)),⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩,⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩,⟨(m.pairC 7 0 19 0 (by decide)),⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩,⟨(m.pairC 7 0 47 0 (by decide)),⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩,⟨(m.pairC 11 0 14 0 (by decide)),⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩,⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩,⟨(m.pairC 11 0 55 0 (by decide)),⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 19 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩,⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩,⟨(m.pairC 14 0 47 0 (by decide)),⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩,⟨(m.pairC 19 0 21 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 38 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩,⟨(m.pairC 19 0 41 0 (by decide)),⟨(m.pairC 19 0 47 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 55 0 (by decide)),(m.pairC 19 0 59 0 (by decide))⟩,⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 38 1 (by decide))⟩,⟨(m.pairC 21 0 47 0 (by decide)),⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 21 0 59 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩,⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩,⟨(m.pairC 22 0 49 0 (by decide)),⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩,⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩,⟨(m.pairC 38 1 49 0 (by decide)),⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 1 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩,⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩,⟨(m.pairC 41 0 55 0 (by decide)),⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩,⟨(m.pairC 47 0 59 0 (by decide)),⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 59 0 (by decide)),⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100441601,5100507138,9395474435,5100638212,9395605509,36243148806,37316890631,39464374280,43759341577,39464439818,43759407115,39464570892,43759538189,43759800334,81366276542480,46182978195473,81367350284306,81369497767955,310099059052564,433244361363477,327692318838806,362876690927639,433245435105304,433247582588953,50583172648988,59379265671197,59379802542110,332092513292319,340888606314528,464033908625441,340889143185442,393665701318691,464034445496356,85771840229413,94567933251622,94568470122535,367281180872744,376077273894953,393669459939370,376077810765867,393669996810284,499224186818605,19596021806,27651444783,27651706928,23354118193,27649085490,55572729908,57720213557,62015180854,53959954487,57720410168,62015377465,62015639610,57718050875,62013018172,195732667797566,230917039886399,160547220000832,195734815412289,230919187501122,230921334984771,195732665831492,230917037920325,459649822396486,477242008440903,512428528144458,459649820430411,24427991116,398961164933269543421546574,55572861007,58794086480,63089053777,55033827410,63089119315,63089512532,63086891093,34536232497912903700567,169343313154136,239718501879897,239714204815450,459650896138331,486040249208924,521224621297757,459650894303326,521223547293791,450852653797472,486039173369953,21745864803,25503961189,29798928487,21206896745,56109797483,59867893869,64162861167,55570829425,208931102888050,195736424386675,208930563919988,543217001664629,472846644777078,543216462696567,208932176760952,270505364787321,208931637792890,490441517404283,486042933760124,486042931925117,490440978436222,481642737930367,552013629591680,34536448719079703908481,244119770468482,261711956512899,230925091967108,261713567125637,244119231500422,525629111111815,512434432610440,525628574109833,543222907768970,525628572143755,543220758188172,244120844341389,239722258862222,244120305373327,525630184984720,521231599505553,525629647851666,525629646016659,516831405510804,552017925083285,31947657366,33021399191,31410196632,31408623769,33021464730,31947067547,31946543260,31945494685,33019236510,26576785567,22281818272,66311590049,67385331874,65774129315,65773605028,65772556453,67385397414,66311000231,66310475944,66309427369,67384742058,67384217771,67383169196,60941766829,60940718254,56645750959,302267762492004626020765872,266113224183985,266113223659698,266113222611123,257312834621620,257308539654325,556419732115638,547622564827319,547622564303032,556418657849529,556418657325242,538822176313531,279308438048956,266113761120445,266113760596158,266113759547583,279307900653760,279307900129473,279307899080898,261711418069187,261707123101892,560817778692293,547623101763782,547623101239495,560817241297096,560817240772809,279308974526666,279308974002379,279308972953804,270508584964301,270504289997006,560818852565199,556420268658896,556420268134609,556420267086034,560818315170003,560818314645716,560818313597141,552017925607638,30507002302834934255472677865918681,379611858025047785011482843,25962752060549764298613802255945949,25962752060549764190503218990452959,3723878398533908715133967536353,290175846595386507745562851,290175846307156131593326821,35421892403824187412712,374784418815867902207693035,295012731564574974149791981,25962752021863400147132925538177262,25962752021863252519119547878772975,3169281252668854065077653868786,25962752079892577304352679485509876,3367337155829698736959615799553,1851340786573205404646491160354512563736834,311907879299243541086212356,23909610725211147211013,2416152839,4026765577,6174249226,10469216523,36780085517,38390698255,40538181905,44833149203,3490025749,4026896663,7248122137,11543089435,37853958429,38390829343,41612054817,45907022115,120960507810084,129756600832293,116561923903782,116561923379495,129757137703208,120959970414889,120959969890602,129756063437099,411265404080428,411265403556141,391706724319651455163306286,33650680691584670011695,31289353326164871090480,33650536567599693697329,394124871286943072905269554,33945864629959086248243,472847183614260,481643276636469,468448598135094,481643813507383,472846644646200,481642737668409,235322603573562,508035851194683,516831944216892,503637265715517,516832481087806,25962752060549764190503219527389504,25962752079892577304348280902127938,25962752060549764262585005237047620,25962752079897299832976133247766854,101210296648,110874169673,86178107722,37635807919851809476940,379619974628471217820340558,305892768649057683332469072,3109892780192054758674024436049,111947714898,86177911124,110337102165,111947911510,110876397912,3179170265135377921183988191577,696975387951878086046353748768247048573274,3050432971794649084212494340443,20203726429766389912307142815322468,114094936421,29856974723800339790458176694391142,28558900489821163078034899138744679,27599554015103870439785,25070326037989090763931326180462956,25475964284228668315065503156441455,461828554846805744978694513,473913975381508598435877234,494455678061052546466845044,362213089491720272475294401758472852007816082185458053,115708039558,2297839181240535331792960917895,24339961177120204072243441976840585,24339961177119318538449310005236107,23041778044314926180703757176017292,23041778044314926414897535674814861,2367220645020199975997378335125,295012731600610359648588183,2060145022143449308805405741464,117296390357397353511685126152612004619517305622937,2139382855178826834701491671450,113021456795,696982703006230876627884922821027457634720,116243075492,301056917940763964056211878,24989077512599129068293972283920807,3793203039553154290014651683240,2060145021258005580073207730601,696978715322273208257674721511243397075372,5709682305685905030576451060872606052309701037,291385511383846930658562479,36750364204313750999473,461828554846805749273661875,295010370147117758516138421,85080409585223917500413821525277938102,278084965896596592349352376,20203726420095426365493659035701692,3050355591687630447788254073279,3060342529211794655077981491648,85080896343200216257398988732896514500,111410909637,84567364038,116242747847,2416750342639168027681126224328,113023685065,110874038730,101210362315,301057360662582140735721933,30550979072081988686288,1709784646780773366659653855012440492937682,30551231273664879989205,113021522390,2466273990020326973536880857560,110337495513,696979375635865440794415236090395668845019,66464969889521584183671066191439466975,478750269027835068952154592,484784271504135513069195746,3723878398533872666537954611683,3819501137640591845,3070237586602510439716137669094,101211738600,2198811231504886504404969624042,113022505451,3080142315842685162934636974572,3080149578105511013968670101997,3783299521305122794240196153838,20203548093857361500525246817014257,2466236504464184582819367490035,470287788290532664729211381,105505985014,470277161668759962972721655,67797605706495997883648211980384342523,301058836672367999631790588,3070244840157428127491185906173,696982703330798930958198863463721223918079]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1078996640148471545310671247254523496112339342721931902365584419924082462808037710435620379147221974357647789689760534165558931102548088952045037470905143340684255850230255740344999517703870467001037236630271515972043262543464649029626120314704629998467909993201227888337082396437742997799125982910411562038642336831640263639226487895273223951246031746085534044246143078645841231918744380750826756007193182016782174045827480643762732919559230625912351093692395105197067215189676020396620378785672939571980601262046259244152204892788291698368200705487393260921603290540474706784406856809974183035246929814971950492910710539414995167674075217139732052874982051154791837188122365915509353485638603358082539115124758633025912662779986527229119184886855677916810890700988334481691059480532164997936127267280514701908327959379195663059029305956299556155767910672215988668938133775878048207084622601539953148631491794414089087162904170211185323599307158803202823318964813594172392224458854106591113921608176614570124016479054885368355641001305167634638615827680264299531710159110551561913732206281189440328508402880498704075251542104921311447249695064107329829794336992147060688933185379436949758795249019263795983137854716910036360090174250005733924576986111736599965787384527630106525538876631973320623690111123201151977367023916387062900314248121234261988167652470867512646914664503850013135047888358385806334755876519970850187981662268927328778079684236604552328982029464308241897787349454437444904283145506229737623341257933563964259171208035796352961375500723793292214705217489732510033836654868611631630329291544529429919466590887350529525621449422306015019656614719740565420351151972221357091281583782950430083804546841225347360392346690950892218668886136162657675481131503577436845105419583244122468730303345522234145596829264388615535726928688483884407413936068862151514245538084756470667517513272351953072395200761712125344645880142026944544567275633804834988747261208907171238699816717023206266746434827187109172650145712115190392858904338079262398230276981354501016716780613677776228538377124278835543927526258882785349823709718507342936425628655511888088138723748181556162823043151974557413349783036722031746631369823180252272057511108104046928842964861920197323491756270431644173577595090647021205956856193187407279220899174154169662848261201921036648605985559169315716484193006929841610027933098774985017741757712178534164735273348622661620975018844861557350434178703017749578051568192134152735677803664832793949696523396989680609522668161777653376991481049593398676268319844892753643266816087820614242197027483367655090794400881717293628714852794583421071563745524153319107605877785417987666326299240151901856636627993266150098221259744328337220402599740162070961067094623988115564518753767936672878869867993426393394068434356793055811573382751918677673877924681180372608005002458607894051922255944605847677081985595287956330492622902972562301348879868317238664802420038690942616053860070925351340048152240384027355098056583023769974998171388630900913422826547291005521304199696873395976142563133575404762212290394212213378344252401972672221414271834731851922022030528648730503653374409039978294951517827377583728703012173363114758889875023791847436083429626274021857117593087877961602146609897426021993509787278858897423847728954258335226326139572115989508575020852705619460295671743736049914107684230741500593643395697671967615253048524455493040515006890877968204955828008360437702430577458275063247082314600772188488904187863474733463689803171772121159558719424699364961660298078955453338034298415126148504770700625786882487672108456476603741776865975927744889617783375672301685940304642457075359798496803640967942427049175615918177066898146419608837829289534515785452495237746817274567319763580825061267225484798649743207290716421870290176591341653935132770758844504830758007346663319553694910428256223482646664388947955250242748087122819576953879394755838836485742321090448930957161024435699676140642308672615807460252061499031606589741585958105197843412323357531014566957918335518183049634328700215901855637822432060738139877330747395654109891364043487849556173441213256240762331956009804943535098919934526942394361081204893879894018)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [85080896402656397139494066357909393921,302266581756288517379789314,111948763651,301056475002715806500065797,3050424501049752422387882791432,3783299521305122734857978089993,4060590826956706340654743360012,284130628156466261864092173,25151445801896717317554086385226254,9817300338970708342938067867996689,114095002130,284125610047548079492993556,3723878399419406515654096589333,1881880445346907620353327534614,101211345431,46773449806549502104435078530350984275945695023644,696982703330274003277621201394617241899549,1733320387077744279796490441247,34536232493505190302241,297430878405763610013012514,3050428136091370625695795515939,3169281252668854067275066937892,24339961177118580650671964993720869,10304078169458791172989369094705702,1733320387077744297390018794023,26043228021892487421968038046601774,302266581756288516842918447,3050406367162458202950262493745,555392668548685884668290331002590109766195,3525793483219698919142050632244,25962752060549764298616001279201845,25962752060549764298607202233389622,36602664210315653419576,25475914766626949163754738743677498,101212262971,25151356598886822673028004585443900,3723878398533908730519077163583,25151356598886822673028006196384320,2505862680440595587326104212034,25962752060549764244561809829171779,2565115733447445761536896995910,57159562523592106204728568221783953991,3179170265135377921183987667528,16877015031739133515244394089550409,1742383304118481565179821715909416628163155,308312391481982579375968852,86177976917,2050233034920795848607724900957,301058836456188620449813087,24989077542822864908519858592584289,70456386216624323759461067773664432741,23041728506159402222755218484400742,111946928743,86177124968,372358007887384040822149738,43204940494870398008804077117526119020,115170382445,94768239214,1742383309067538119304425644374300270957167,2050233037134693367833318298228,461828554846790351815905910,3367340786149004507199608328823,3050356800613450082208637424249,24177890131257704209623073411109502,2466258268521210764347567149697,30992789678531565930457468298039939,250273620774712451441103499,30506011840789780536677421177148045,479948568225676996370371215,4288379048182891887777912722064,3733781910583041524623105069713,361473837903443337249165971,70452816175774495827795735522111001236,101210690197,479958604479581744309408407,70457359891139638563532955323616924314,110873776795,696975387951878086046353748768250269405852,631607277945756658586032111525664624611998,268405146651481279625532063,268405146651463656569279136,115168023221,571733533401487125740041675792066562626234,51629088833422806441903510367516317521870775836917229513773914,1143519817813162639794622500962392465819649270565016419,29856974723800339231959038557590373,9220421164553555295498956409906290349909333459214575768481,28383391776599788756420886695149068937511805133650843973766350234788467669,3464769503577731889865537432751236626690839888404550806647695056212991]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 417544980195155701656931369330342957708961555537484701188803579158356428995568470426947761999874685808079106411068112981644735290196328953070070938404085241785487731747944409983326776830598621691742755238952700115138024582881763034081181245729412603639960865412352746469583136426029350757409923416517083046682127193896025400823369733243970796651507597203801026576129527735886575681121912495505302991789166126145929348722829396692648177684930735543197738305603530433767452421498611306424326565915071338419261742258073437704968703448521408394357427406981654273049111948020859402351800150526392253438451126633898437838343770099383465435652068316787964716511067774639536744568183261142995745901083233813219806302706116962461116111883687460416774891744122683048449218214251687827436311988105445506687117836376885181762962553728107565791610956610080813378863357804089245833461984866340714672286575374106272470789023296688563931305098276662220725326226728968552126789615612735495005929746110000777856674897243232420837149741920325583229924164632481071944612729475789126551781444217389187561586976695147249991211197788731538882251026560370853080852971304010337343643453096794570198941337839397992250279326973773065434457776023031228944123497214333317614898122731997920397882255641736337099920217159974781970816250425640646654647112960558840604850279649030201974321084231565619173411300689598560906199321989497963515962410768674873102917748622318432794578525228311905358559334800292416124447516597664417398527289756945558069150507044384581723512535905408358985186555123817887971449265162095600129840300023376235434855231534492231896588260813691495653611928220473736692267910405674950432354338837408866906504834909389950389141533864242609660545242563694588198631055963975579182326308506646294086208238927985614931621723344553027151918759762525726431207459492188654525356206323245775262077258712665644188758494831183468561503784778820540212493024842924962692378754427227872957048825399005139167458477168395864808003469100025372384940117202711595037715736655633355399247030696394594358681966123930375914782852093992141131999746647107513486741503221299149401578399171670227824718221269950070941808287014850963892483195911325653066355196164868781692401904841519697685952854539688774533150952566046728351752464584640619908323046557365391724269089430958041390484330728019739072038973879688380834718503267300917952415424284322503201040824389521034579777179588936007504848191047362336295657680238627913314032194899448626069919153129267034275549103021289513043994339567343056543810116251220626319497540623781255462647247228992717507827020135092342764193849005596772381095957779052736472866367658594304622407674818818409154216029083634456504538251940248291400296633362989643155682519326504453278154205086781376980715592453064587685114697222629366167320543376832280226959684752206952844212246745389045886177679744687988544276818852872989599941800457296778920803682623103868002144753617333484620462851544721085372269329979217005159497168597859351299404263542049580103011056236998689833736)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [6302379007986182416096486403457357362469583315355197936726,696982703006230821012279327862065770959959,116242682968,1709716200788819072073887194270859068347486,1938453072505124126963317885607733932201055,301058836672297609680688224,4248764971648702732978275488865,3783299521304960605267365434467,305895130246575282252059749,101209511014,114097165415,115168154728,628645820816735386098162812894729693858702747533386295109864264819,691534197451419366315262964140858274223222,195868859424670205243167863,3723878398533908688737902826617,29856974740725743914825768682165371,28558900509164714169729300489081981,3070244839271966393151471260800,3060299007143878265344639767682,3783299521305122776637540635783,3783299521305122741453168022664,115169989769,84567299210,379621450313938518376617099,4090301387899555467252322342028,25475914764209097614608468057953422,30506011840789780536677421714019472,696975387951878086046353748768245974439058,3179172683282165060019737007251,16795568475838766425506169052107927,250273620720460315686311069,285334240503053957113156766,25962752060549764298616000473765024,253892933046530587658666959617190630561,2275946055450592365708566922941476806235301,102821303462,696982703330828645146361929322973008729258,696979375635865440794415236090395400508588,2050237874164552062214156588210,3783299521305122770042350048435,2466271570988042082564615312565,30507002302834934255441881071326391,25962752089563983969367094224262329,1742383307445192957154036380741738002027708,22717170344465971189690463112795326,111947453631,3179160593728676871368181159105,162184964378319173067663356096038966466,374776154674522877107836100,3109852885197285618142229107909,127895220370994013727906730510039206600894300591304,3050424501787622185336264856777,75638419354284229517629142088375858297025682380041,3723878398533818651929728488716,310731275580229081830036750,3464769500966089745066339752767447267825414861672171671151919351371112,114094019945,4080405121582948001594859853162,113020540272,86176994673,110873253234,3179143669062061910572315121012,37931063913599496590788,3464769500966089745066339663559019960854220208610553158712741455631831,3793203032468739777818263033304,93912765742292538810241916643097030444263298012638,769333376693251545524238553900968009853508773691168229,213357888426427710587240880756477302246,555397985947615214663584220473437112636903,62234507772958247508458415834251123927597176519523403821537971444113789419064317022682493619255938405374754166271]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 9009067222276525879161127443343201699405996234703325785229739782427930372655727846588606869975182948892860884774870617343417100957627402178941074885378351507671726748617388812377801455717391793718028416700288570190694740050088288940897916887929556789261571323787419216032769725550077831334441003064615454123249933438628269234683156769577405489915711071228826686341086079239481615096874903334896719010057749721766380364152538617803364210043184062066399023392352733991233621270683787481513826102297466158968227627403548740478932128132669763257718938366577859711243990235111667874755876190393123889561330538417292984956158665081299472277606690151420989569519654973843410370770770859399200794232756148113786461582384378996990374655476914510778402260601192076724355215642740826522591868816756699570903723831777058037636865703859536432370220663446902055099589462646813642963333087090611388539215125742024134093852893158709907985934567322211345538514806715878052734432143689964744786021670250538250145736228587918439525841030313430734756224480824731094202282194746354947630783842060959087643610291267505846198692431849014542393380242303942614320096088275330742170706656412966309315875810167737276339714251814368042185318789393980897651986213259014546936030871732268084985080625173188188969271425800076288828840718357087060110417142053543135701298844417521757364207150987192500122324450262874616013225481073989098453144136481692630221171704594564552063069022649966021639797635401688602946466016617608788140337207179379402622343326402628402139275077371191864554709953488415263078489293514304203072441660775009321300276973615942500143508030193911316612620194528064324954730617145139319629410328395576247860418528874537271847858211759329280671589457426696372574645242662671227534093808976864031454951123052468207552859076675282827805893427827612150689044748919110384180723782145980957274571014244044268134829882736513542802271791654519166534969954822305379448386746212370675204543855718622523977113220919971042466325393156783346689459766988907486154336310911852921041367701168777135776997004861086820325537599693084967854931749101903767077508177951985331780227728745877648493109081718423008633553232540599362706330760799013832440204108163367040789440582599012519115674433710266147438057980999727265116306082292823586334448904450118443542034669621799066008783071773764994887264960173899790732965386200299009760777034801820114464071991473470597205900049298726667114847111544185374914666362948788352074138616220142198554336601633674555248487762875289767817551890068321464706607115146187181230112987746864832967962348580298560493245434761651424722030735682638731943576505918304291040571139410133785230604438150856022521734395595408539904735873288570654339462221568826567722877825102652527411574376824914054200603570466060454041672178135500624394627135131359700229935291291509589650053254533973933391220821093030370837092821488165017489951637410164974670695243160799308660649524160171048096842116215647289733406660353868944)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [51629088833422806040441090150791208419221626101686886470686324,109799773829,4549820300882864046527025410208304708802713251,461828554846790343225611981,3793203032468739777816115025614,249922448552422044946299815446302037802,4169663750920776907672069609312,3070233959825105641224507955126,232516745231681186920438761533721379232487625133983623106063592586358299727820,422945495723399630371761335602232363441604714638537975080019728383]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 270548318377062070742400001749745886335434542570926302893973554843041207993521224500047643186997417453288119396220256915129819640884461669002400853746113622097516682602387698066656254377420648894791974709203030205139116257562690400082716586134743312946466093949567333458777211519652703646176861070089320983736074035914257660449765310261604176731705457123170156744239642605629423754799733409439901908182779552582594530794801610314740959996454375505924038294982767527591883358828237635004091247763747418536144524709650692447261083562204838862973359643650096629895867600565297654632370843495427476988521213411365159516341218566478569012790533925813298647378471163011527970716587525768576966061697910336792536448269136640266886721869482358346610973273909654975461107263288102446335032671180573018693059323654614409988680731521003330265566727880324982865426343565746041420228147697795791842504419624999188622516868244613689490145856023601449773290130871170799054137840001758016586422379982334952740428702107742562124192408860703240504362892326962120738848992239342702423751497042702573457337289534080223961092400833616802641017741414453539067737246586803569495163501602463610312515897086060496827634848060281623212156465120888620136065151521958183052657923922475826437706145948850909551416357527213863160441916657056264859403815197459049620656988916093669860807179989710747437738354054337496644890458355166540351947146182426459568061885022912153127745605939560389749568461396200389855627553249718087211577111388347305171148243604995513175850215152505265668453065948034620542929252452546594498183632436882835892206227447999144625013595825626394127859325984059367681806592190457065186628589650223477120187318841161958367225345703937684099126034287934342998053369743335780574217204267943562519828512241480555342306862787527618303225108376114109527964028604846854700543769468750004694300867292042125304945675174342983827484772886125484184793355094094120089077542285113539201961276379405840179768711323318636556699245640525061762870226978681940556788719740362451149158218942842662242685509935477229325720830926393094980791406659614112075784869966577442154454766312649016934533073401172451481179118299585744183573308213579056326960154034819958299889385502212429002943859325284876694758168511414421834540952746989673025798807732623733458752644344800391888182410765850678268454876631966343653997244615028084248022356416027024661605418533257688112694031017988935147913303892678609353190698259969289678674298428837489199251245667750923964289138650369434452613215362312028124701153291770796327160815487711722504509706818746978472546867027978783962922603883567061682843499685321576234157477352130885641178301236440933424405742284742640921226883581539165892361385923399665863319094953452)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [3179184781248341435964895008832,372366714822651027402135617,372367305118461386107787330,24340010715273661904777133165549636,4080405121582948001594859329605,3733781910583041515824864041047,1355848464654430043798363842862773011486808,388074338762350189234427993,29856974740725743914863152077510746,5397335743342004957008384139956039195459459163,23041728506159402222755220095015056,3080149569840360739476367480977,239270126800780247130634770854611949714,25962752021863695313052503131986067,85080896313544063617944993504364599472,3070273863969513885511768938673,105504741560,305895129976429694563031393,769333374998313278562442643103505247240399948895656329,232516745757480786296014865364464710425153607794804367962226198665907902781836,305893801864919384413313422,422945496385524513569774710518774776283815826597641012078380489105,20528056793568072061026324066245011,3819512132756871572,34831632655246777522582,3050424501049698372594478258584,111949289881,2416744296976998214634350713242,3624823851101936661010415196571,3733767407458171298338078071196,374784271350003903954098590,189424401348636873194902144500269455780,301057360662648111433390501,489630011036498777707059623,84415795448678549124482310457865509289,3466348180898822679940456749483,3783299521305122770042350180780,70456386216624325530816945786311743920,32470161148251430590898,454574999821002989960436148,379620269776376397172644277,3783299521304906568672933288376,85080896283817780883480220993607145913,116241963450,114096773563,23909826915584906828221,302267467254038449236810175,295011108088938300936133056,127895220419994674564521869248765150071068923042241,30507002209747646145135223412332994,33649779844097590303172,35420667275173707651526,36601258895891119217096,23909718829193849739722,34684040540910610684364,232516856279780502975416220019999204711639223722944623435219024379918882347471,33059484033738884520401,23909772878986988362194,32321614270791040506324,25962752079892577412450068075026901,3109852876342722328979213031895,102822353369,37486702611429177891291,470287197922664710911760861,3723878398533872701722326571486,25962752021863695313052498836494815,85080896402675740690495679971961870817,33060384698677232179683,3723878398533872701722326702564,374785156793719442012576230,3464769509403446339479707296221342202978267665139649015871061948799463,422945496385515530815336265456713767301860597343019224169093962216,3464771155711325581210292288184367387617495360508229971023896144419305,3464771155711717947966548810888870060793365603175928331002028139387370,3464769507595126082278516154582737913408209847826219363839259171527147,3464771155711717947966547115977788464043883076903686678555676459833836,422945496753401260666892311117932088824220572919204830186046396909,422945898585992040029878083543389383852490991221552579704005761518,422945496287423842117004726434170714734792283827507710497246845423,3464769507595493896175562592680890388391208661713579226100242137913840,3464769507796581890932581527419980352451558188653059100415576813509105,3464769509403519935191571802961942444792720791175262094198369648810482,3464771155711325581211754771108933535603315257103910088874959647447539,232516745797930578922374761156259072797688881834368552526457895605813858179572,3464769505586649713319483873911886991561773070227433710878115383646709,3464769507796581846027212523583522422076330182446410768633343220029944,3464769509403446339487380625843138400632108206290897832901392676592122,30108185147923100735995,32173968282603196324348,32174472685761461819901,27451601799733551110654,34535655966782998518271]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 130286183991681189472119203725721510718858664135277074335229727716480368535159664494996738730465514027491748915608503466504369040682303693763261160727798770537593762502326413615271834532045696518744049205221554773399479396551845892693521816728033438943163605589630262228374374909501513126722328787617637734361477033241719670810279627398173265700238220276398039709688127905427421095225515575078965279613475593375950124162827282930977397373348847486392863908415036277830422829069418189966134970736265324472380576167465776239017310678060771657667577280783434901675885791790850791963960591917628982744484882408344305152723963346653258048285334532259948863986418704269476940111615024223341644269303937856563006961779995407426686937646102890329895887770328773985422746303324329863865452122058954515064801674617983513464574907292900905285315550762264516753841497810690330661681123663405940558008369844509068174503686165065687084073626690105434790510543721971733960358229103586537725447444202663516364066996261241984244637479091270301642088936979316770394355497384004388501768675302773499589224270950810624274993208528836241277702106083448951139651188493967210566672444721325194845737342867127465339763731381835936746518067805312159001561625267130058901038404594264582400807637154468685463069278743613037141007937673019854244842322662050120444538767793960149845201573151589049086670259912245830284511464701837990296240949337817201580151968175052116171266571036591953964212707097884617389869487419284313309928907819278779396257696674512677298810415993220979545738780408507505132409371413539005303330022715706281481336220513471469023262305861848008704165385510639365425166340810913451328981258899381285364762901842606903304426511159442118182149445394523828581349010897516080260034465333078846528181339873274849075957529048834033688574111998982042540833161070675537281755108288987213658419448749938004605647008456756755980785453264139681465987840080583305309405168148919034018141589458358965547633334334364440165514272407411969873595579434684236257948457882840933169001439330484481388045381547358627585193560781863730578438568318636976883989480339816968221832599486374050281945396606522029399090018691565838606353807253241763371923753118279883352858511588323564180090064491313471547402346834772740448968391568796123685826237866755875615581064658552750474184727961348044071509672682380301791183013855316040307981154915608076407183725142656286173147062997168015541442963166369820889776915678901220228524340834714738947999153360944079673684911646503409453169036246192188044477062510155883045063529240400987429729481566277642801856495382806466617493082594482940887046153655575341858219338766994769507964817927310893780546321369296024119658863317122478741020836430526109244272968624448299774210575245307407336815568089338770011280208370160669978803589483236792532430297950045386347985512035054413757524161413740028030741399164450587884023898007926110412504689124015110582982139900412915841994113624035741133524892336213543640558571953928993834269605514448450847107452110247219901753617856413695966680987545873060726243547008896791818574902856516208744819525611131264817)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [33945288098829181196800,34535439789602838223361,27451890065298370402818,34535655962384952007171,31584104809011551476228,30107896891158669957637,33945288085635041663494,360275537912893099765471751,442485446296811935570008584,442483380261475680100227593,336094069753274360757033482,319167042423477278177630731,319167042423459685991586316,355439244338615427194231309,423142632894712303955417614,423138205676134613663029775,28383391821036447450663816287493177257545782127859698652679911565194861073,372364058473490014717516306,454574999821002981101967891,374785746963422407639734804,1198400920284492276967687264789,3070244848864345375677988149782,1257819624170995367112986008087,3723878398533908715125376588312,2773092083064675681564833225241,3723878398533872686328894495258,67796956609947007405797159546214554139,493256788495342665231178268,493257378863210619048630813,4209143638755366494641562393119,105504938529,475112864947218479671548451,475123491568991181428038181,106578024998,106580187688,107652291113,107654650410,484794898125908214825687598,108725508655,108727867952,489619974782594029768022578,109799250483,109798988341,109799709238,109800102455,422945496385515530815336265456713767470220442685830941555374856760,422945496385515530815336265456713767390992280171566603961830906425,422945496385515530815336265456713767252342995771604013173128993338,422945496385515530815336265456714335387592865246885854277603859003,422945496385515530815336265456713767331571158285868350766672943676,422945496385515530815336265456713767351378198914434435165058931261,422945496385515530815336265456714984424700182100339420589645011518,422945496385515530815336265456713766578896360255107588106976729663,422945496385515530815336265456713767272150036400170097571514980928,422945496385515530815336265456713766717552898800319734416707328577,3464769506390143228439234686621411146249137569139789889194159393118786,3464769506390388469634333125328186655302411043506541783933097673136707,3464769506390143252388862463588714260891029313294448511466262120798788,3464771155711570765527400310039931583278041128442438285800002649233989,3464769506390143228439234686621399182223619843921653574567951715539526,3464769506390290389919717708441251721092633809637533052460481150622279,3464769507595739122400498957315060625873008267323592824732312241347144,3464769509202677166659489232857022718214250098008310082852698620598857,3464769506390143228439234686621399182872656951238507028134263756954187,30255578934535570725452,34682797512225863113293,4863988760683453008,4863953572553267795,4863988756925356630,51629088788521821898306767374585686417022637975558015463365209,51629088788521821898219653758452374724484860991898954459159132,51629088788521821898306766044384134971131484891401487121291871,301056326636048318546352737,423138205676125801732086370,1267804147680352996499180034660,2505892906980683546669371759205,4169536812676645655879899421286,35420883269812655397481,424348016777308802272926314,522736861222880464553241431856947595975275,424348016056649290152483437,3464769497952835706805690860426671473629343506219045753197231923436145,24795342688717003561590,305893801810869576514280055,291385954105665107338074744,443690829170483356947782269,422945496287423842117004726434171607378692291415233292558549293694,3723878398533530386369204689535,3070237586602510439716138195584,3070237586602564485112032074369,30587141450182345047163192283667074,3464769501970426022728208050462288747346380838189018536298055585405573,302264663006639271734516360,2476148492572930182314990344843,2416735833167861145145346497164,2525695107773648276458404780685,127827554275181783114981985171480584870201601411377953968921401241038210293742811709610639,2416739461273719756116578146960,280495733139332452742371985,34240472021809630517907,37488252071820866034325,34240327906621554662039,1904777179919648468036769909113294915553640243108750212794748661481317636661320344,256314706512447436019899033,2525699944067294602927847086746,249913038346299138246847887147439757981,3070293205454462146271476521630,302267467019816075650636448,32174472685761461918369,3070244848421623515705372252835,696978715322273227600782983254887592303272,27156778182317086841514,2060145022143431263619228375723,232516745622669530410353158471456520309113458619525105923953217246537374931629,1049896470536797712518548265649,2476164203885642158507327036082,25962752089563983969364895201008307,156865455810927641108337172640423877302,162184639830051325739460439622682811066,2505885652983044014309769353916,3464769497952835706804960109608006022170241663802687611683005910653629,422945898586004014112792735630998226632421915414049578560137370303,308312391481982578569747137,32764300128355721910979,3070273862641348312204681222852,94229535430,290175256011325970941254344,696982703330749378297483459456909171989193,2228558066273847025726294825674,297428516934256593191148236,373576969906822835255122637,85080409565402373451361176314947869404,277153449228916991009379161167478528734,2387020430027524740010880539359,2416730997464582686614689028832,24989077562165678022353925388540642,36601709328421623700196,5174273840196140618334971227265175119138003685,82955770598,285334240448990937893739240,32616654085183168977641,127827432836133081481425994562967249982469957229720247672250592558598403694258837609421547,3109858921414632362678089489132,2337514919485481402737951382253,3169340504202357646005953633007,26043881727984345999176293940337397,3050424501049698372588841573112,22717170333585195676965467746671353,2832520458062155433599218326267,26043881727981984815934859117730561,4549874753373461475668332866597104210155805445,1125473186273193690495435806302118689965776031868656393,31878856388623303711504,3464769506189545722053606831154625395525429960136456175546730634189586,4107742508908419859,28383391789767441487700048340489662053845569429681955501847980862832810773,127827432732377940997598616745727367936415277819806129159914843807345795791099903196699419,295011108088942715088804636,117296390357401341439061396144050761128065162091293,37045314008291889781535,15603934659713772720519267266747833809661597905281347890953164621494273005855907420965,295012731672674566862412582,29856974723800044570495395249560359,295010370201160965587344168,1904777181024278397391153452729082499475162357970977186849340658234978746644732713,232516745379980640046189645938720387599138919664374878234570734894387177626410,28383391727230634495487697637499330972466898686156892684075992605482982189,36455018197933184129839,34831632655242214120241,3464769503175923825000409060342281611243061336241768142949252219181875,297428959638095568348846902,10304662541236600580203819610643256,28383418787565133002275826185759752170364423170368140383073579404331227961,417094461859621027224689467,295010370201167567220513596,23041728512206245164304390127393600,25962752060549764262578405214034754,14317775396168736609713656906336584863557294936,193451598171349688572156761,28042438110221288938331,290168320341799025710209885,3060342529211758617482721499999,5397395620408969733193057233077596967095442295,1747775316915128980677936634074284507208584,227305653569584767202827146,25962752021863400093072132722432907,272040040677724198036315020,290166990302589735440489357,290167582453918325531745166,168822178809387606603971444087015480208,28383391763434346276081430850826196014942735081003403385029332832439147409,2357324384901662488107598420882,14929656121781454110424799922887573,4248723863004630468084084710294,1904777180140881852926022832314421920295424046833944274090509204005879623636130711,295009779833293012843764632,337305357765055501694081945,2003698232086028091747653624291021519002523,1904777181024278408910288299023123069872379143926792739373694674390269706525121436,5709682303027043341339262131244037075901127581,461828554846816746537982879,3050424501049752422387882269601,34481304692310739782954165007096739,301058541308287839143500709,34536448719079704206246,307098446706524521676905384,307090477604956506113711018,280496766211043776005381035,3464771155711325581212850897336931712791968020728447301139701596855212,25962752021863400093087530717977517,305895130084535885419649967,461828407020607583086943152,5149856654543550161683992724341387257647420915510355088554293553470395,3050424501049698372593137064893,23041728512206245164304391738006462,301057360770741099560049599,696975390548056228293004827296912768932803,2080011867345974132072969990744461946952645,4050661917871631396599383661511,3050424501049698372587767831496,388084079850297963568536525,1904777181355562248365977317526164066003506955122800463422652108813990353322286034,3464769505586845884721336120700513565905834459414727406507154276785107,28383391821033635014784359291998634343310300344157758113144151686475848660,31288920883831541242838,5620305079047159135321445132250311042361596890,3464771155711717947966547115977788463475975608001439906685153423825883,3783433726238289540885537299421,23909772878988867476446,658861770069454310715328574237959507876832,374785156793719442013101026,1383073708244919693518825412260563230989285,3723877189608053051911195859943,696975391846130435672271264922239427550185,2227012519653604516969650643044061765901290,20284568800803837126079475362962413,30506011840789780536712614946053102,30506011840789780536712617361972207,299849025120701881922100208,85080895838114635599865756829499792370,33059303711606328695796,25962752096817538851015077942565878,24989127097901136677734560738089975,301058836456188616423283704,577178715886279451109385750502753301634042,1633473012097155418050391376332923274697727]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 123310442905562328377083005087545220635835598938234297379807385439817428290990248595819096589401735838568836649017280366271296678336222631917568100278220091365319853711339315761091392853621348164937026691392511025927472314291242888439169259743232194511774361070290098496534811629273695532106020725880953955685568070673803790125444867408686146352154194454452566740775807073400291459596314388120625318976435869441066977691200083665912411203669804845861100216214665497489302303208410904957786538079068172128021693649740752455214370362114805381757391470855890530407133616649160649117415914726709522876247472274580952511281121217254945811493418098673645719929307569104451575700549517311964085367500622895697583105602001096100970001590227358953069388518681792502540748298411706485915663014291599735336202554453106067650732468680553805680551687778494927584104673392834878082598409346387093097977568817983272092004275035479666963707396251619443005195169894307215078838996851566268049465086457210371408892431039287874987317031641395482833447000412756209865521097934181836273591926333823445367546403619489314978489843756031491018343575627227779696560156172390209290348691638584692082278103509710193609055048606322503066553659966118223877716219550590496499054463094829033118116364881945510196140802240038763275750437600177883170433237723423852579040075255877999215614908595348516708165160590810439393488434659318644422010808735039676592455028896409500773614328501603335287414460599093364125050445895311259434975261571282399789294455106943835809777692359938636894244800015485823173795753380686044266109109827120219720388094943672385694705163411803014029282554744693139255541840604138179653523092264458514633396884280234157544767068239250718702103266723834495221886788093778980291741424330582794137930292045923268581040261240055647198740921160769028857461753682365906166764002516977540708652197593271129674569793027080371160131976941837385710933156023576865581136723923983676332181870020281580390536067046815322013091898424949623514532912346310862396637195787331631714032682934547177577205934486819094076164042771293455629761021012886591595010721759909422695948857759410539373591806834347620881360473089596718321465024543552434489393190150690882793818526263808660186692094181897545420939954193913053147172920080464052096082479669288939366883425322013820423359062940286625466785597548154799365955059798131928462578365992231266175105956963389187585743690467460420756858421722546745404463102710106011534116822215350472176438457888469981050354979463548986417496810048463982160046955026575139956119588086361104848705711848097619627662417445381477587985148054590472313853939897300339459528574062981612034635332193723192579724299249202773618460462633731637600071300129419829455000018473197189237026918725874685080473309196580701171710086525668075885213164693658632098376035431544064789664357282190015806088700910848147113633366971076387935024881169877490732281758454573362486618559336150994785224608885714317637018309412648030834722826584892201489674920724312062704674240061326470448910389057623096847515973524233312363093138429530374497689429540865102425033211518448682169519487581625847004492734421840199068152572496294333846898960760214980420969568717099716490523788578479013784148143839487855927128248685665740523338439666486461989571491037089691142195040268734076925366044835997071578801166967458327371991529728333543186238517711274431204876364089486190695445499408764745305453027523175752083609973795155472510370899762770847452132881392565073868295879715786665882620689758228415283236320058846894228642353301953868909140437775422592979616841218820085177651238240023001511837804356567945575084574583101102072008626683166709800924858084858816776541743458120793606684746098532700647709975062760470162653463132149444497661457357691251393206902390653618)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [696941492232277942986023552320022304398357,229723357652873638582656027,32617194543530491059228,3464771155711325581210292288184367387455226180158702324590118941137949,28558900518836120726619945607928863,46773449599642536651144237882117514075196161727526,422945496409957629391211608161480629656692094886280827143057218658,5709649609331364317484795047654022818803424357,3070233959825051595825124318310,422945496042158699583398282155477343140617890817783437818992696764,575683577486607126433736628964183219123365981228209728951913162297595425547377060184752750804650945322466,123349762897952924287885478318055698679755459557315294901654148650089662283626249120980464,4715999877981013676310428494876683255018154714437986556567274371920366072924266940317012603749192574559919615]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 328219684760353938886465541721697996429647843586483567079337877276640725521613019038598638209373896022137339413412572665686247631898440648895199688302237495939006938779287777410536281564284460709563598948442826546118972381236934783913621552450701444673176895429726582752894844317918126745193200020225995170299188657692520053823712099410909917535858839606628170518757385055750825862451077335605497705347267947349031223512959975732493769249543669938900202830987329924017136884896685447277661137772341031447292162334702773673009905923342718910649081317064755729299091871010220929261421486625815038443804251625498734666270922667774376460631484888838516064534240463681044910850131945491161802272435690554493163793984545143633185997775194854698447280904008971606797534533041167087651672906743888761843667350258862963618098537651956062033621035824070483121841407774748698574762324752767865457599989425642389999128308413739528477972523300802350589892806765664246845068662913342775111958310920976627169675169667806614025746219283614138909389813683582940731779869925311421713801783945099366646286398558252932354508843720223288879339544088856667599642523650131574404986185055279153108987775933950645601031369565390498694261136007913205382209387185054113401111641525905258855463321409150280115781221545943859409739406370533553508778895752238234956932287698185571396381286354096384404445115684249876128395776574213660138046829421391267367063879576937050143665345278651437344395281797661227079908164429751514372854659140224293053426516075143951310450097618255554984061146391445085938789518385852351205722210375786526024019817016688442229850095926509630758356838158841686436536039607910377222844822009551237922158460913438384543482611039527368281965268987124907525842288924619616081147414305163869428874934226848171543760608434981350470551669148175342921733190643655924121086235874737499317263271375192614798238175646853825745165789120389246420302749534977762463511603584805857999759565638199778597686849286222694385438974676365785943847929927762062810668182136740230143746415971728616495842468380967077271910848413451886575785109507350299968474235162924435396228532421229310778614320358026907609741882913700589053456809464697124624415751221230153959523073423219482262959574566514101198299456230466796295981346314172988122016143163637854631172244558588076537093636895587875835355725164871586805141492166170097013445048376283960934347458268220539639274700664735215492811495395541491553882709189636636156273939213680340929780448468107842754946018289512231653303710506643733362432986992915558083418803378289442116587215796346564639976666032033865929533520018906283290033973589237531659379982065388365746497842083152889737935550015817522005693735576492386207707837104584576380752274679997255073844283318081394995822420466263980737339157274113428430473)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [51629088788521821898290432491664276719283402144560847759777319,3464769497952835706801306087900291864799442557821279215400265639173673,2060145022143431281212756729386,44214974365898902536844484252674918008472383725100,5709649609331364317484795047924269582771232301,2416735833167915194939288624686,305895130138592277502959151,5709682301693920647491898338134494794155171377,85075865751010491825319086883372408370,3050406367162404153156858977843,1904777181576633835722796951098894065683415333911608820238142913378325768648433205,1047162329732953093401587265394170410409847363042707378187050260552180468701785764196787330620,3050387024349290319090063023677,3050387024349290319090063154751,10280484773196678802038784927969525600281706550581042803495125248393002025038917523904997668855366,25962742157029450015565003040398921,297428369414349415783276107,23041778062448813709110373809430092,494463352122790782643543629,7601558050696443016214319091137970288889610540590601215571,85080896353158139119080468975996902997,28558890586300848794977315641630294,232516745595683253661612824054184839606956434297498181527720833484171068218968,1742394605801769922833408556609994625031769,79761955851730530245056306885221883482,696982702843496172789538371354309520531036,2505891698054683772647979490911,302264220284781517201022560,10225109599637741990550980380364518357369782053277582630511,28383391789768244883162390777938539835513894055004751252433129652488150640,29856974723799453842295492119535217,238184952586128548187151986,127827432828729625659373445482686596934766250574326502387436355919419522999126070655884917,3464771155711644358243186014226371885441669151630182842655511554203257,25962742176372263129407868882034299,5665004573425161177170812983153790784528588417,272040631477986096472170117,37487819466748268158599,31288416254140858670728,37488107906035924115083,25680714304861597834893,3464769509403519890286202799125484514417492784968613762416136055332495,28383391821029617522554139893184449035678132831221770978260738974761787027,20852822964247396924877779189243542,232516745797912476965192501326664690804446929332619487184257319178502587457178,630274048386891338086205759363072087956803476134766221748678631086,28383405307590393429616239622376341487743238104729400483935531247900466864,2377054043947056028433671003826,4558181615811567284,127827432761999906690281148390376685043556481278388478330666323096100439843286385389641399,85080490189924980418096507144166088376,3070166259093691409269766528697,374785747035484401603124922,295010370201167567222087355,74445774203715786664649797383481401023,284125314881608709078589120,3723878398533872664338930376386,3050512760898725635339514945220,213351479115658648808232851994165288646,310731423983107889223966407,3070196483124643542324197760713,2515783121436420671368144133834,696978715159736605054662801764389818605349,422945697718628751139927207517010863396195074756453435483850973087,1904777181024264938810182591606993209120059988491090083478711279025018766160207776,478752777568851908727480226,3070233960267827498993537195939,33832128924828120125821589575049124,3169263123504034417097611059110,226094366260204621716725673,40641149253296855611444515388341057109246990179180520415847362124650258356,2060175245436675758910058471349,36601078573765005844407,34481304692310739782947567937331128,308312391481989175639515065,25475914801685945668672159140978620,3783299521305122776650427080638,24339961177119318538453712347701183,3723878398533818623346989604803,3723878398533818590357076352964,25962752021863400093072132722696133,25962752021863400093087526690987976,15416473566350498960768513977294795,27585225980556892053241351174397900,32616690140372225662926,30698553024673011179472,3050406367162404153155515981777,36602375751210209681363,3060255481682175350000681492436,307089591747032948176330710,307098446184188333862723543,51652612997558112591832,37340443892473248227289,422945496361013562921013884852942367092207352455058720224095150043,3464769497952835706801306087851287880892837956792871012412440315863004,28383391816098728795900252118704346361576090085764542685201544390843998173,442483380261466868974723038,308308554216915279507202015,276876482798848542256013280,302264220284781502705278945,372357417537512892522471394,291385954105702490733387749,272040041236183747312164838,513811036672437910421020647,291384329711228145885454314,454574999820965605759786987,305891440501511969968037868,2951402603913293970901254086637,3109852876490368361153159929838,4209143639198070324804252409839,3050430545678742395942117089264,3723869935610413561351290265585,3783298311641415384663353434098,232516745797912476966026274686252123279932991150023488255229387166673355579379,3723878398533908750318340186100,2812711000024906160493820420085,1267792054142494204109090365432,10304553583165017636569135665094649,8600633083084024112648552952438778,10385792154261403704605976006795259,20608176124192823071773857920720892,5274040587752291319977939710025725,30506011840789042396628126946467838,84415876746671973370733302711711670271]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1983767020043789199103824077625542965770365827498397534505786057034913669703343943436802251710846721595166025583207006389469469651678712306172301530084174726814808449365236881689994422176321244124800144963392868896154409867056013860506842473390286558741064965023985728331286269756608634839494027892503408772227958176985655592700635919938895090135961179439860302979446006156717418062518891622712442365959931385326611339743580996819373796359645701416425219284708535607223259025586629562715160084513890144059760310379168687405047376591822416058554423272957231370223099185898054273509869096364641155550226373152040180887809410547549538111131564508497750326049810947798821969793388320569955385943189625562929403879794706972007707010158691785577591467669128134127837043374855081101616327557399545425552077621155547650941551149184260036158483193160604240142357137225214639639040035585897354790199118002238046437608334724447608402417960988953139742574836498192347972382741976832138362867956557458480870774301320202758818905463870852329012214559828721172935701944474013792269379568465671695522708976963040597921888032249426175526905494739360378940205368704201058192366971230500753356749103819687468835153219441407230498438419099093686097397752670915823351279946399427634443716015324604513383537533380642544880923767129161825266343165340840127222612976926885295187201344937426567708186403199515894208365463965818500955946569545272623466573704313735585545364541500540487071670131998413484348846887733857033803674966033392506712578735917636626444530845183288171724281728471389678510752625932729889978002052990125509760411479360130091002647949065949524059399595506242726149728500759437019780715447141702520985550205987094092838325761598653261094012852348272856138756310385934275663199289192217257985730864415872014348233688657132350648245271662483706610363467641325190275187342068395389818727062855665475420167918577898970237688644868239443943972971974666512934922593659338447645007940680478151945995554972455829995436864455585588691529799293658662876486131285054606567503244332360157601141401960376153421379855893525021733774528143250679265323178292521634981586421369711377417921764799243662327732755724396568601697583679025556508710574600916213082870345216343250818017022879235542327518706891231296199570262711312428971854622213900366362349500796802599789679051698239807109989592441001867330352809757961343564665158239176330043266288573106932331710056597958373122160045100478714144723372456312660638955619147810755422984192451920014519457941366331520626413067945231014736346943357609050912338416707446154850593086403017694869037277450987741253655748721319772072611182580545205403218851815661266356099083054421185817039377757247228778594873032055674314153790584563376867863359815855781237131384253547207572322824481545909720675054518602448316202305707544725576678552950350886172597077615689081024545451363006790473960203844950537808893339979719993351105428917850800301200233050154220412723608779290753797570864083112369550751997038350532340261948460516570960235768008627078005251606636553522637473523146188481425643614001306221925268303468969985550783935404118409589286102662103430536187656085119794575924339103325822138684716153242121677905278858059419173547305032449206625064727998720643014770635063532)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [85080409565416877166995646704291880960,253907698650631607918955630976775790593,70456386216586847059251190246918004738,85080896343200216404954926920842092547,61151628056164430698994070552520237062,15603934671475784274401365754447273909783246405262090782342788701935688292365608329223,3050512758685116346494368751624,85080409288071160260177547784528470025,127827432828729624775895988262240388111182692376577676860584985341993451436052447207792650,696982702843496172789390761326740383604747,15612209517943605191394862202922440310777487372,15612209523925131172426983630989572082039037965,1248182324174529051580930222212465619796093981994131470,60664682252001687756168255950697324383790985523155014730850328,4961077789709088819756410569849516814822457746616255908024007530782745,305890702577699229794443290,305892915610443749014708251,37045548195469024043037,211586961295173613380837406,2297839181240535281210862247967,232516745528298197538892233654534784943011802699869950540888172273408228106274,85077488393296385530404268844738584614,127827493566755377921102525811032103666455683870694443169622226163859502763849704794923048,1677068371670753600593998911891938563760175,2228535090779325331316591239217,2337514925536680037839022497844,2228535088418015971499210842166,1904778086643961872147087083963221008640164179878454140684417750189045888570007608,372373504827760416759914554,117296390357397353511685133406609644165061383102523,305886274782577214113620028,2060180080992452322434877005955,2228539926335264039821157900420,28383391789765231334798180758020221633784203745618809960321506733437395082,691534862065506381993547226121776928301197,422945496164752356541739810656933119986759823503695864904278614192,299838396859524363171668147,232516745595683250447295346888150227686628346310822501060197006816250497507513,2228560484568226127152182829252,1904777178925850913993870012140279808560186010373885118370854295997814915669598440,10385851577798189617084234124828905,1383019204703864575016562316485651154084074,1743228743095197694121862144236,127827432650834976568701653347293400001335153212548919414603815194145272767602818062131446,1842262738935684133750389154040,232516745029465129862072734255104479788528003417499191953814462514474959937785,307103760846097398615810299,37488107697126567354621,3109858921414614328486222700798,10304078168249422613473980783993089,10303978863749071702000592935499414811181523206,308313128414886849001103623,232516745326054164693855246947336927336320964589292023626624230046216930369801,15603934647044926721900295319098516813230185891815715820566736347931611204122192027936,82219369763317445609812387722598224954527704195367,3109858921414632362678088966440,127827432650831358065912987216186437927981188908188019971108495401323839958205289162777013,168166490389061856323753023863194558905,1904751846755817004513905802213280606395821228104407855158019314005842425549857247,70273941137855107477191933777417287830235753095489374930303897452304974783276716899737826557747438061,1904777178925635231128921090612912901222407958115192539220562488776196006746169854,1399409918365073909229606429177528288813567]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 11259401569537636295077554570765910987699036175624009679529637841013886889482914960794735984593444396381826126674829650392994038599792488999768178759007206847715523485626556134972313183737609905529602210547188360923315871133982045484504083163530708021271015140547585118717311285509530886455078047204593455310888552115966825670747741800512294070146687573798148501084124359038209935492790354537423211327760574643831596516469192466150335771144619685880841244882978119142141806129679979414722899749591477706297146481738521238544037816131060254502525152627528895690393203116787951601197562258700028671833015934128407646214286000560001363544084044401044768311419741818222207189995283859014352643210669311924100088126555240996880918039204546692475692781333680722462732370672830331231050585615988427977731311993052650667929261174369893749936515639560005829564009137621689885593904992586217519470175701873663335632652299436308365493411218994686227327350757937302087608899500804060275925448938470765639156236313135445132262671501164452797489338269537610996972636742933867268159036135445212918056872983583136492701622848445148724249695579490387716184796995271788931660784607599185790905967175363877742439156237227002474184436721643329008021474394789317102911405313441613073300036937508400511622043775539092789452192374633723299879944383340611464078123964488764431895795332348584329579265885476029238028276720730918864968374103337635838097222447782102805695308695609493483060587251436358760335524898964164320696825669932015317201237968518409753279509479553451491137589101828270784950705724540618592576121612641463891325855256941883917817823387007139639312072562446581328834007210627004705416315404116505032952079888880428636544425528139329042586715424717318988305676582398570097127660772814003130016018801810936467596056027435293135974701824653766037521468692226743154600734445250974632012497110104391474362207666246359734594538277664475944646509777396678516130904913187961415794882691541957672554562460111503549960133107107725031473630363019042667809672709139776417677537995688434331452395633599198411262911749614295503823409507984884194161064799089646663150479254402951391959538707635338705476560278741185954208740677121342090230946108316889762321902800612847403565591726256453900235418752917728640276089927921249998329325749778140069493129948963221540194315787369463997399397926780415400903022700727941266214105427994892538860327890047753389834547999044806549960779548197598772608250225732935381652545750516604145178609706146040079747579967250273137712457504978602659219943729253018382090035371831029380325688016053729961286444197774977647412651392085099212048213076547955389398322822863672935071317143080487727513180263716464789926629119039408578313662289661010819452934231353980392119752841685799535042850865211871563019583145875286328861547302908942204344396477342016546413836512012452750111745442512759407118973917393208343649985624694847909505712721074855966718165005735979369116162311381302339969886846951881729000426766523735880169091169785419698565704354)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [284121477454383237738668557,37488252056408372060686,461847149182795861154800144,28383391781533289419530581016546817141023790168057173883019027767706264246,1128483882054815427291976250097356114758292156196823755,15603934649759687263892229508972679231610116539619262292493282000934566412189493535446,3464769505386027660069727434240639005194296897229405856386614450627303,137753666422673856860522377429902136530600011211506,696982698705854903083654755735878830334709,144903377384701614801874621962836517622,3070244840157428127491186434808,4316031303732320324158857435616023886352878099536690029309,526859290006386758320173026808596665796537119476818687,150907894869622587603185731867889738111368883315458,2228535090779487476296339366667,13738636664841775665732691451995916993192436503,3109858921414632362679431144223,1125518863418328187881466711678507912693119056117769011,28383391781533289223365164378880307894625219746979167947359644686559748940,3783299521305050712448312386381,232516745474320705317807420604381050967147714424136415447228502754302110737247,127827432650851259831196731043940538391512665919416746244850146609618240345391723625489277,127827432747192995266870127562938518672964254558290484705184352046662749905252221669090193,70273874327146668860232138594900740534034739613177698269981149676698260233902142513995009217107076016,272038565226472660842095537,70273874327146667038905943386364252741292650062832255134430205482515165888074255137638222613682332605,30587765409447996043008052112892865,2047298245255517294055790867933772645671874,70273874274180251362962991496669596432389295444669295185558233640825484755182047342898542345431294941,70273874335294811915652442591218054760407668022094050188591902593931781483651738452277731264561947642,70273874339375847425896355057242452073782855624055883537777198963558564594815487883499397110828016639]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 3909126925027483462701543906706708370316872367505672188889054408234776209159874040765350712097980512948303133265709182204786084807615217114932369412703703270593933803379606984922893357612074398226252345610271048825565798509687274184362469582390552056739818976610152814950118092290063790588703305458379305200097601716222813886969585716823371513562087328486099649210889513127366651384815218970238735080279202165987658116698633632377951983209051925777918955988612632384110842495019531136377339445305402253686142679825400560435633023454312579017019483648207642200255467012503037569682116943084469237519765137266972899359848096173292660052617834967273583150008494100424269627927405667136161413320800368420115267082910446095795892494337022214089347650671118713574505740886914444813230347528717799792515945377951767102468914225377743353493388263415451354115566425170402683308427638065486286788739886570565032575011260248291824796052220748069567545853303091461070409014081543796275701947173679395873624436423161746895514796806448051515712379944001612283013263892842116548698351121078714266263970796237310578632135280692313791078033272245333165106445506085750423533034632572697417592638978977296900877431946958485565216784787230197271377619706107921189309761877193072390426284328049498299901391472758780491917738988061263406862220465388019061938235556498500537218184938987543825663747931447160721052474000355336080937369298812037009631595214278941273991998641173845770990108578035939688845097453783624030621075409627072199594460276517321844302949403363594812768257536703055830483260289838331741627050419110273744356769189853085399595971691101799212401713320408502743825647345247409517064316342764402069437223407896693083420699801741863184277562128040139719344155210500696515717080692899118747368609356524296842491637236848301655674853744340524394498823531937281297945412145160997133143932455768159723975719812414532564894517739798121996649654154442473171963136883750907702748858132870818121262294686771545537801864257584270495523461358453850534209965633186346920615732539464780450653781851026222835130336777092506436994331803728646464952263651296671548893724326208842848453639366084328979600915847263745163270994974629585715879154110515355735349537174959336825998475028122061024495143936798225779407317193860241947680398127541909967412172904577673864867173267242941113435314719910882339603553841783143919645822151883609196209286057683528908498610917460916923862409765796065738962210661835862015176969665490588295932400328046392550884612962200597648814833668674087121714338083610268488722812178450790146427363550216566619274021312428364472785990478432032155033115193545994962540217199083637554582347325413735090943227681290537401865493160017058562962881412138289790878131418126473893840698269324250568042989040730993062539809610589438713712192153961359018374125475759666102998262738435487643751705246852100214939337489115513924)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1047162328275551190678908339922565167697601816836075616468322348106445625655710761390713873504,127827432650824119955921428213203755822461159281747507783690958759310920334971893803918435,10036544167209379842176495767230158657600889958,1904777178925743074205594422482016507764906804152741978980704570935520867300320359,28383391781539114618980877164004100221075631751301210744671142301609502030,1904777178925635217963478389582106814950602765243392757706913332976709260211397998,51629088965126026534541204282232221737591011232336971297629602,3464771155711717947966548944693341251977104452390237966892197175272894,3464771155711717947967644937116868237982018366800465543266770088797631,1904777180140787430574073032067966876857422765124104529541972624778472880673138175]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 407427790351390864523659218110421242452010848064458943496648085159921335314580944756500927467015250718146954661991582597160654792075123369455825865116069076679112924931640964258057313024584009557491519019534189286800446512136000879882498625424322567129749659344000889338055961799279482908293043425692570077226554930491123426429054268444271310176997655469642170300985560077143557244481768556436887173458476241268535258112378727849657262371993034422165837914455131664780195589858324339281876244717771137197463527592720209169281577608666614462280463673942827909167643848985877958545065823664288831437919628902845138309557731825897995024043428214916356442683275729125212105799521980158278844663452428022790223512178968279275274573793408240299575700565141695035519241480887885299834114560644557627042946692661475133834038968880251395760957746471569904736043982365062224413633073837990284882929727644669112134790914486311289962926118327413861644274239124182396917164009770150803671962755917119917273494501474303862608785571331090999836302238676048270593076708448107747377168710699152063330385918725163442978084629023376918974287159177821131776848854874157011227991745627281102843486783363764295890857491501822300783819649438774410475532043030370833747424168384910924973602186764829076477203900837706192780561256607320644216109683070924298296445677875211275755994881887651774088370228496289958976825784296331652114162912650581949311678519673678035027980617280998472700238698022042209679576614647244968494831712694585797418570010999553994811183853967636802938113273081033100925624498255425957896551921503078092709940999636914778850331679504212018770544472726936040024593139617421033855031829054276882354805321829690480873126000433341518793252006188272383344920334769605322553192363716747726529956510387838338378449825940767036300806174897647828087958057080181263171489663244591692070284350545281744519894243196258653064644596588886676940363221844487576094373293548304517557717077828984760879323426701274606495524416483825292079934205553355968622027444615975807502484897728004056535356188256534847606238375543108036391496661736894955626178442561578505883866389222533316130945398509642915592817930230037755367563939948504719385073342309136794234432561277541393737248630729409979234803372470556272133951428752294976913103713475921819004021102969007913583508310332182520554560096429787081816692757708182342887787774655064025774770184912265931776535716800730449121031194078499596750141099558020257790607539961609390125626757004398489061136362483594135827560328462612910729977618164999141296330665189521558658535767235292674329417936596839792727790260686937707560079895947055229130934211504179423040162307013215643834679418257236106915506442010042933168557464036510748282857)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2505874764828293120124231493216,212796772756690750714390113,3464769504581700344649067828053692510003652843291650224932470745998955,139587679539010991618061380283449617961382667724398,10385851542738602978499239236576902,374784418923954293264590472,305894244640800547561449098,19797890041790804217986280237180557,85075865770821159674155958126072833679,25962752021863695295038106232694416,1267796893830737750308275660433,299849023607386843272226451,379621450422038109479052951,307102578525087812459996825,35420883443539787687581,232516745622669530410353158471456520309115453191685529029222708219228841748127,3070233967941727076852239115936,1851340786573205404646491160354512563906210,372367009952535204732905124,374785747035486605189785254,461828554846755158048351912,10385851542738602906435041685710509,14929656121781454110374215408592559,63079919600645620181841024996126413086758209056459001547597494,2525695107773648283055474550455,2525695110135119790055116449464,3783299521305050719057461847738,117291171400380378188986839405669130838108254545611,37340209683300512245453,696978714916476429529413804364936370366159,28383391727229630110149228931291372225920160474573503579548937603550979795,1904777180582485736543398948608515804386845260397654367641070996122662540038547158,1904777178815436452417349363328026805430890615367298287948729450729687638346737369,10385792183276066169276841876661980,379621450331966117467989725,302263925118853128749950686,24502408684908899866776931010029280,232516745797912477367834345536961254830624714892617353726593835090236377310945,3050424501787622185336264337123,32322569069099636369124,299838396859524362634798821,37488252021223999973098,22433835080338885355244,249913038346299138246847882733287089901,35421784130494945863407,168827534217347835416743207786672629488,290166990302589733560690417,3179184777706134175465432164082,307090476037699436669544180,307103760629918017554523894,37486918810581583505145,290167877601823504884573946,290175847388020042164217596,696982698705825187686861018164977126614785,17663899846303076964073697593491385225784403716,1677071028746471554613108445519322710714118,696982702843971547809843369277776825296651,310731276337051519041939212,85078462147038648756967722251363067740,473913974660849086315440025,232516856279795312718182113770575686894728881058325560187068703098795883145184,1904778086644083201787347876008556026773939235293892477406733476272162343071033331,3090632922212811927171736653719926950867922093587644073725230336335473164404598783]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1713414960749423559256015345022269955362912446147089144193967896621188567906533664038898963511284603651104792811069395331349256503797705652007223624966391688839534445164211378303922662624692812406604717930686853526027166471962990786452979101894228535903995523076528334463252276722137483872210786303858787481158753553926207152184726087133571979552736836797880656048876210568980632448804829501143080312712739788141112816464888080341106683757675761520964253502889888963803157712347039967329164590225551453137238393769306600209418294736544581534652598960269038263856719595640244507172655016123349860542977005301948896352684926574084318330502810689310725028976962297237189163059293680987723892488749700581982624621080670360876145881626328359028584701430110400378534539496007868264776228819438097020507986755469058200917201121134304391542601076272519831581662278134570275490250463559914463264346436652872085461243375500111165924182883507906471991296662218798047867555119301671757716132107481098368263895064209215551708978384169349662204703765123054501080098684398930538469338300276919074980798158492446723064672492538226896617759419121371028343532517592112096588737504917045984694489574985987901932402975356537498951996276167660473496821840839680131099352472828384728920450864371585168550777224305032048115123165608214645071278826811339199987693180707342869150369866676540336045360386534314493197033181723975541278871278110445813177153408564395292142631859917263720080561389635739510132082699095396723751526682267599025077504705480857199934408216087260439946829899039277496355974342906904738055084487264061235092061968037263864908897265927092427204006697717944866922941538113270490772849985281105155964519727158774019835106494953225173616495385627138493059011830991788112042955034928429250244067240604680355993919156669141148711556279906899052391943090713532425294643366467983309873552502020729581289426195637415030080766262605196292842324639625746621769786680542197987390332271957133062921599076892489457308715904368462681745194706038985842695087922493927623357538765247378630297277579236177826690527231316494417260487938810053490808755973106954115760297677239927447854388563659345636192801537994215597568751699559051349757710132644795509209430432249512493456112321947329362314719696594917269748663406472243220240879284518080414256327505406138981670097626217474540345961550278081510955589334149305291325676647753658996462000121773387657206010704541117393500678729489103242424318001955725293237057263354160290532104499245273180557631049510781308409768581805661954851631124796427320260625489248467662826707839404037887399160278140731920702138931617561074906411393093346418045670492100461919171113056101518526626545317957304248605825811143061703422562012871037772105377236095512127223655011481148658772124724705057164579997767670862180221929228484866578126201554068700795281700586500554122638809241879298720348271631152515825848634623103903136526074076887497898847928099544529161419264018447640452231111431459461119934891608974149294924968890623982)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [423142632894712304760727574,18498547963760391418614599689316376,1904777181576606836280203015107818153810187158749708821539006864231444901245397018,25962752060549764262578407898851355,225993748123297664182642430146966759452,225993748172820101457336099659630553117,3464769509403691571690954724229269120020248423547760177337945929197598,15603934671472249987073988648152398381164321357281188287990164976298882376458644138018,3793203037191682791815397779491,5709682299035464655925693369731698959655413810,10304424798714567805537474441619507,422945496753344387791731190561456002386241978301743160576262973492,305885831898583260891949109,94229997624,232516745797912476965192501326664869237631106931279696547073468959936092219565,85080896392756504340539633194451151069,85080895838114635599865763428180502763,3050387024349290323488914844009,769333374329236476096640590368810380852858376807623018,212796772756637965832399212,2221613196508886039370622960773298802338164,232516745379980640046336786470039564453031457797854661101957287023142534818167,290413232182263237193257294089436368685954788103240161026959092557122150246778,1383067060644012975570978890669187760105852,855683115125497215059530637367923911867464212581803782836912781212448714377756940336232562003520323266950,112546956050975889640748558260919122830749636635019,203120790380200595991832972,285334240503053958723578253,85080409377227021309897257387905952147,1383069723238527350539486697791023301175724,51629088956159713989516114880026319502656609332730281103108526,29856974723799454220641849069545904,28383405307587379268316673172988551823541411827561409827242290433569499571,85080409446566170472139975737039694261,28383391806224294964306585268162815293024057701842213539965251206784133558,3723878398533872686337485449656,28383391819388331422876233605402568753482861820932262979298227707116956089,1916655063575693999298098441904903649044923,128627755303740466224549656710306991843078564686268,1434201154771884466913994323118542797825956061580762683447363210974970820808505128039120841154,1101584942323214181522807468286983732678180488249944515,3644650234838854561046080104901,1904777175281378343828893335655991514730427799086580598425713909686773322575129030,128624276387480854167262996789136448477811091909065,1047162326272099786822111054615344857238719880325340846293900698453718295973335322186314099163,139579116047406914187329197901857014482057622170078,85080895838117053451504992681966086630,383170292933779820497694561782765244140753908999137772,127827432406262181008558478342380569832063599269358609216138308132840703084181711246010876,3109815400085126236027799546365,3109815400085126236027799644670,18243599406844416342853579603623881207827278335]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1667666024543267675167162284959565866756433474056079380791555789203024691437177315807099908294602197678260974700750164123337389189527329815388408477202688756430828920134211863751277506184224198965413927854548734202498762597470579690217349787439249620951611709032396879880005587234016357949382782405221296873575315286848996479832746346670433841859152115935748990291481459407492486151039707719130368390687874792331567688358893820857002569380826612457406765437185597081518821866816816459910103437846468355211946440976525161563228576496537661033840361244334952453964800651383018550187046829230772342707129286550670829180179811575754688365540809926873920403953196951081312443116366075999074884311271694487651702685458552089791138362415540627099123760479380089124006503841062733853229355399155803774468076406665271031113821984587360015623965439740138067490156324435998896042720216450756387319204562334515692868132633177554480038828619593089459645050486045078296294530416215576901564708747042794548115615072766199297140013498215984734250150291681171409586616593176416024002708111259124806329807006403389032992953831199032144203101450318143365703728314446463710287774589725786351384432568143312229193318415573517199934725013882002811931197709318559789439759348231471855811759235417795079686823370446059645584317184304054680496983851011950520231312426872756162382251893635984354769557467729806514006011437847875055184797831664356331024071971395240815677804705187367916374736925616921054741838281808975055797441442774010990829735679202766297571116119828334656539540193388769138938837406587850382504630452274872691676528680837132640654387029891166473632897039330291081761488540767316152510752044006059948264144272792303624840772996466384336225571870904375746615566029875454369698043789156485578663032102742368752484830596317575741594848402336387420573034512493893557157315589631053495431109406055524501697635171467314992641644618969900608925133279496710555142818207562619243793124383072044074506799764469758580418880531338832344712054340717950780677969979021702645105007839437542804546542257865825080542788536951229016595762838259235823154701772784595008408330368186895953163628483122519319387156154168931633793973433915123034968680436679883855003648601056706569897789925884195266382073365168082244072940187373524886962335276948621554244124707477866821181528446058403856357737331742685166500589682742601201173133725804272632310787600383968924245867929267597391220885718685897356947734778863032351997718125908083249702714060977268138352986110675831717865294563470693249102432225313644406914663822439536411828384387724274384952531530958704456959045790469127019746658971036483425821949577494676223822119007024885077950245973253255285517841149233916297558236878826503526585025248302569889827984314037961986208988250538457223520175517231865234988189094916862422152748230297551826829877210200246327699760727847392517335231314701761664103416986967540943001052987224036035072427602171807647024936)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [3031252380974107750732262181368417752174160147732762449204767592251936042836503045,12750427562641786503986608179802052707581348366308836308993990680838154550425059084477893447985702,310731276337016341648779815,310731276337077914300852776,374785747035486605189294634,268405146651481248755067436,37931064005960353720877,45749042318667342391855,7009621682120123442897491936539635728989673969678176351256432507145333956731878220569569483262651925042244155,232516745797912476965732032549250519365439012039664091489026964999864255949373,3783299521305122741461758978624,33507808469384372918898545242384962,15701080468230212646199895975885553685433952835,295010370147117773816506952,4209143639198070324807473801801,12549970998361618833857574634800724145120955515960511194411000133697760903443423255269494201920074,887039541916594045178223764317308076322837795551016802248629576448763105969254323821370190471768537213522,2486078609993132530298377611861,270822702007711306288638550,1047162326272099786822111054615345259439124555272817004743937769360037082679634887068283513444,232516745622669531013175604426462561632954839791531149497489929321370593700469,3464771155711570774510154748484993644287439031524892795360278041504375,15603934671475784193503423194241305792157520363223481561890314890677298378020527975034,6302379002505105212194986511578876689983878073001385568892,1109328481019049873395005074048,85080409377227021162323304798229539457,166171431005100277556888149540350044802,210374345297958748374379139,156867889868458060900203347353665055364,3464769507595739131375580066138326485901973155687124642553330291092101,1383067060644012975570978872648191911570054,1742405238327671958754223921191744663628423,1904777175281378343828893237639140104622936338252700910251259839939667968821176968,232516745029465129861925444044823323880884732170556996917860791290480509987465,5298052465590456290417058590304458249534714985438473754145517130099338,5244132572256155010827724560130418988187440696593392609183309909600907,5405892252259058849595726650652536772229263563128636044069931571096204,5459812145593360129185060680826576033576537851973717189032138791594637,5500252065594086088877061203680351317187273361565549295844004522273422,5338492385591182250109059113158233533145450495030305860957382860778127,5405892252259058849595726650875782609829543356086657292160141886401168,5244132572256155010827724560353664825787720489551413857273520224905873,5298052465590456290417058590527704087134994778396495002235727445404306,5513732038927661408774394711000615294923812140818798333994346012093075,5351972358924757570006392620478497510881989274283554899107724350597780,232516745029465129861925500927563442636568862461802456994172368374792708106901,290413232182184250965784209172408075299837111801096921779186626467117859547798,3031252380974107750732262181368417752174160147732762449204767001884057093902903959,1904777175281378343828893335730827341631243991481080219152945128217180080011618968,5513732038927661408774394711196621926278798426937297355008877632105113,207399393517500934830187043770225565386727260426433588679253068309153787846432820983638682,28383391727229630110098327749946709306221622699296559712365530226924661403,1904777175281378343828893826144370579496210040609772752187439297159420468814555805,15603934619905051392646297219610042640094012444932748525426079060766090556354368580255,232516745029465129861925521882573918687053574357070548648731197666815948040864,154185807221653764119561143223939273974046284120277130472582080700290015248184969537923746,28383391727229630110098330307931386558478138356754673857290350229698325156,824300440224428348711608877971643252695330207636909916621215515313944377862677565385652604197422959307429,1904777175281378343828893335766749590821285948310357893577443090654387386116680358,651671433787986114515266005035495893727734719823033521109029792423,857892510128385412125810536352146707142468453326754311270773789003525478408545415928054233462196953885352,10480949485119724879386242690779553543484228916272198451610913109467650508744052384263500151794345,46773717361052687290543653716889826498979113642679,383170293335367460637113551777904443512479657166285502,168165272978969400483782692774018198210,479956242287415232547072707,20528215261982803525615111791061700,56377825827973983316677,232516745595640465319985260763516038696982020556701447512174125286645817682630,232516745622669531013175604426462561632952845219370726392220438348679126887114,2337458097758224101335254608588,1904777181686724692363432153413373692142734951068298796577704298179645896339139280,117296033371223016865958704832009554993493043915478,3109849250008075445636906461916,2337458099824367543779434048238,2337514919485463383940321651440,61151384419650298246720495578549463794,232516745029465129861925521882573918687054903666235588480238160068773247396595,28383391727229630110098330307931386558478219526009588458097070027149880052,77655979083599608443632182773789288776857449038439025222232438901432513647571288335631901155675515735,93912854956189618416223650954722726799110522710926,6459067786204993946319322782130580301257032420511243021349674384860183451028754744750103026859906316372224918,3464772801216373339892392682474902357193432605774587204084241670253525,15603934672379084634003886320829063150008667040601355784657607788219754454843770448857,3733767407458171298329756576730,9220175660043179030473204348756089537725951694070435949532,28383418787562922383465386281218390006977126546431798065347056218183478239,10714357139367086731799352856061265296634256329039826845881884674562746103776843956154216847977444,1425323503373335006541255133969534359802484669757693618251975699424201302810048150619285523033167521136606975318981386947645891881978,10714357139367086731799352856061265296634256329039826845881884674562746103776843956154213626686463]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 109467619982061275595519599925669181469364524787814742811388867850397247263680812860283149308601176284187984713905691473085755083078340159216532505011186468747208703392136431476364036903408550726970289463176720505747067545895313887549484470536235723312118309014865391198172189126136549512258790547165869353243764596203145013777307965890566556610695909473833421399586818538354356381235249738750662078366758713863890077182058751189308513797032450478258465518541885856271253290686237296178019371204996222775383735573935126309662485697642057417921365480752419292947626166372050986218337873674599904822729653793879461753777709062869346255866471672926226140926903663412723401744508749421768425739522282906599254777436136886503019773776698417396172196837479231985689161970924097636740361280909343928250805650254475692965441023604863180752652752008395060508852498289271224399514571993137985354909788053086610009148760478187959689593855676346339616876378105624506818254393087467351344665712449316222710539817092947410530408317937123444780793119302306486512311199918257908362240838387036349418065663312695601929621626305872425919802424771734880695430438885125054392554403809128556014478892838470566421689996261943699313937012150482102408168389654640482207788853566639303651504044205998078645064100292090297247053011793946478304821298694325627692920372009973111379520189916603446530180551553482249401702310940212226424592627208786891523860645518861812045157476056054874611669717734344924274028547112901826431899078249340317701899927722617299561105695889563902334156081737121364851511943413848280044591334313859584056407158667722521505694570956950588109369416156004562094892794396409463713045989646994857833310536983203122613251137428671758381800370605448606606695447523818070444774771224068106749591825304189144639859019275080541131864805439977509974678747147513059906616425317110625982184821425095937210518172345126648933121198737257863218218772146981573174319127052085371732795971351876999529450494006231584412112313177718126922092330433356787745282335780123135489462603243492939493302962642567074842783193775132821164184099167821806475359686419942495007029597616857339294933206433858976233706149144757530537406190604474310781190989269800189641057722707199953971350828091917885286697958858959877415028426415087587987033729088696377312246461993924033460096320539685794213453681155817880513015935883358696451202023715281928647970124233425899293463123360527080257387593380852861327325911655496358231928291078902520215685354227501659164823688849170820946472838184911938253076544237767372773383914093919374658901847729199493554459497168755449284757081439696956914942650724717452416267857435086499165421978042825430406275691997551923199340283511599815641614359401661340178286209826513278455334158727242683543067122000130004878822099237633702971221918544165288078860498859976617795134215349714874203223875332036643526467594245676444293229597436597921300108432854929351777446721480290303164438920143703636642849174591034858218558985011241108201922695614898109154119933604201806092540788989182275674915162058962623655198466692084841742370338793056)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [422945898585959112397810612339055389269808102846754301447097986107,696975390548056225875153188067653077052476,28383391727229630110098330307931386558478219526009588458097070027149880383,1383023194335300045155510359189676168490052,1904777175281378343828893703565679033214601123879044851288481444003044609369517128,25962752079892577376419072032877641,152372072667166681475354252415759170083832819526845,25962752096824622490822376517250239,28383391799641875196676104220452332371665766244705305560505249486263463138,373576821323964963605523716,127827432732341751441654050417569605306102727621158103919560387781501577955719767581961681,85080409585215458709097398054878621138,2020527313223504645978260418003,422945496434477560237407537884322037459490087624040711215226203640,85080895838113426231216180445368462841,1904777179809490145702855804415823147811818409723130123143906444812291030201052666,1154338820309295081976303237656927493959163,232516745433880786924068559995185627979410705739530128726613076861239071518206,10385851542738602978497039676452351]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 311310074154598530431479732015053518659483121402201087594075950171648839752864248141990032712505088374992258383104722040129469219451700570820882457010818546635892756704154572906563108626790433891814196334255331988652054584611531583208188074000801545188089523918010198884162609474246304814753970062143962832472912171750084008985702853049772125103684957864261426619370395667710395468055846230017517205045696841655661332837716997198639530751927994654749556389955789894254538970378711455494043194930460487397836758911045424586278107002091250201707205502403879942333094505909375223327453522651184019388567759152107358183014044343004709497413211646598467634051071204686623909823144533429731719003087530438393739799636362539987255838908479841216077803206449446528053578781622340445747130078870338351219867191403255305922636993726565492892682198838953974566693343127922655568903968031248384677238610416745784944377165769038255085198206255891206109365361074453703427219634057472411060738808341972220508080753642404676648766574377350777325115736080635029745797163770602575017319427056541658079357421591126368537745370862974910779003053528970857406594531423616516542656115707485285225973912317052032331655232522464784122438531719376465072636652833555620733844032533799096486770800166473425878625368291776609643572743465673875776149324594275273136842437847588507855751265414596254104217785480160733983231411119643420034784670481030163484301491426912504406257421886215608209180722432074271352476165124976819922931138330470339594892719463943914224814284362745340577505743460634711110330553283476006229140678145760182380039241165844090307542283207032049672595152262479379679325779452017048319156579399490089178276313489525582077351664796440038683762996068658204138122777801291221864258535637139849179585203668879517967201540190912139077826395031512484018145492406582921322615842020201423960028940631270271881607908714786369691034346449510309300328625500787377887805806882026992273166621492982069825510975811557008355221080050130317924181251783098139480583007522066866419958060249678607216439672667066883014193733564134841459935872836048589575559268389664567692318382914170937013294160062080360967822622291110161123619196638258379364200274414648390513778537787933346171812547333183071252534597044729629682334301503166907265481975146413790763637470571458614058918151752467471413685057861785905728274023203078001078379764401366319173771685343337680750679925321679422754386427508591178901294407421741863594437057209156163076968296111419267163761091635472764901218834811819974284902301100590715614518029981649759053182427859998689329336074184350745184018554057925948428752073323589951967590654211578526143012403243953868519594317647217893849974983359838163824344457197373873406348018336497352302991224355254754566410787495397995967467675771474204896103862450092555688521851216924628669377582087740787344589772869801091255440044241488398256665)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1219687656266128320949718480563194133655041,2466271568626570575576516308497,8578353776821041453646733759408900133985921296007065747932086849681345332406999256425012993928836,33059159596418252844728,2466234086612419232978899840697,92816416446910810272894620332210123168849948061375,3464769509403691571690954724229269120020416783393102989055332210093797,85080896343200215667049097790971883241,760349157586033216788666149746616213749803485270126406,628656668678496893388753838286666133186417732156157940275965079373,1904777181024359288746070999119937904532040289743979997014767685199371533659582302,9991594167846191444973447611668103577700577170,5885255842244544611016695167987422614108919992868320227259,696973396706349789276969820066295390449598,232516745676592715958678362549919152583762443261713642863218135569969689047013,1047162329793261268158786449547995192735485820140257497439758230034863122676235844309276864488,85080896283817785163665322033730826217,1285031179854723541911209658019409779929068,8578353798703870999019765825404671479607071833671905433192365977327226294091043192564763310600174,316485394453848430220811284717158099498167037671095125082847835161630623454906208273147002894217548305282941068423154,1399409925262638335228344594871771388063732,18700092864854218860470127367106016346221551124094162215908889973956630100304783650807,1708156798470027043434048875870775682931968035756574601767076267762401282021088589085981613205226908552928606069209482356314690465791]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 3763292645101302979139399212909888093647873483232405247145068669548361355907389559714307681785758707395296303962988104726569647342509165719920006161121484754385930846414374560864683592937816843725486544966709263177144204625812877966217397374986062828972324116120929251018753130070893358648228147747056453687540563398003914508604314139835587900774081617452566305467810245976066457342142353455708562584665501497549623705275648941144176496132733799753269157580804941461592847926266292079978330315841957138667172408404001616947900145087385627382720653146863689836425260053190422356695396046215622374048103723253432082603837699542219194095381932229453242890607605604017464876479571834076370652227024939556997733608941577549742788515837184160945120280336695727548702728535134816926642944405044221238886791026022553705343097711739030785237577017861038685646641226658672467524237848712849911016476212695304185025384220144717943944524220780199122895885071192650331261232705770899852577480519741897152838893676816456179847933878180910946080047176856972686595575986134876369630558218765462206067019091056181179920487745814225141270839701398310470399554201420496910757641502535471222548881286618595113227467812705981957367208959016359685480626126410278071625648960780029838720883744803052345158888550753164916585348432167062264646301523984318945882150236664534223456296378179547894400930862523536693243013152982476808975171328829893926440049515593178240967459371657046754447885224019692224114335465117785190697378746014615749751860617582637715366056543428130040007024250965422508929540290417324061490009266111257688550023791736005922355103869082399873626126961681083133848172850901585437994726778813468592105702962673622414632992221868550593445535621795154765018842485817997955128362867774735693371340406074465279908960523216551599337928693756489198227179971943285589157194515026337974168557193320651778800491203829996592870732538611975946411804861906304362898055508446569286818331143645110658442331936649870632078939114015968110736349222750976889580707793145235551492416736834906874395687497883541770490661438214087575578674762926940218104199203259340574784240641874366720033223055258817576216831868065830038045225591623014451974995853503325017847757993198972798596281449238025929325655790533453395057034508899108921636765769720536546194891009470269837065175467309207929394528398113087075855363752805667359287293405463793411623382053965893913368216488173717535184217519961947399046449104255993697379205865392343389656233111958246856062731382664890153139272803407373941846871505988119423367856050617796565744918936939336249598235368936214243282005126961210840699715042809116444557978783383842139246098328928566381473824046215866248487817975963900013864292626346462034817027161393361455010996024193688244642690877366753758628011697504870634708505815785836479848687604436543509523196690718612344781717707630316157)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [18821509670612031752876116116228119426458013094898637419231507941762439575894093639710,15603934663328189163054806417470257382946957880672537967527808490951810670659432788013,1904777175281378343833112774207197691749537327349597018637021298512810275788206132,15603934619905714054698197420234035589043030410434032528404228721372362188363263815861,3464769507595788084429921028587488234143740300992102262666911567229276,35356928440175168095509360112566467677002777391404559547281770,3464769509202824340103824033435876000569458393938727466506449700434312,8578353805171987431403152474263971098065835085547302232795389038826068773872308470591023223714194,232516745676592715959364932525579234625729140113297578357142327088557090320817,15603934671475121706742193400131144528983504271541736087345089902697917884759186125245,1904777180582647529139117527249546551644851551097135559557925546019466417156305391,575683578855169401143743488566644336506550816468847023053996715367816070542385643097278485704094251758079]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 350066756054495131840595973387134458171163309522920340576576548320293753430436982563556714859484586833682832677160692654076791891351105735371692545552600460825032179951779196269101574637714412442893237024297531507325978752230503680237492276117723440210974609325167898478155400885800267779593955434779757199996503945401018645399222405971040083413505299045926212189577019480302305055692749668719315970634174033442411067401287445178182084362631012019657343204856077904525074840796346051939962080809876742988910189761715954665734594358366609623418902002727974199301785483028203964980465837439311291272216655792345574902118859750391077568004271450081307963034578446616724722266452956838343861700908645420745604546717317624585397042102038584698140642240380367118821232843403579766132569233450414653559501782364570966956116644836001821791156197327030491080225606621411948089349659796275366463546872832158295795767913966275326274839143062618962055987833311883650298389780992493109890590312346869033572179324604954337609539854686598555325181317325405474786541607168051045218097264627792023160999578001326739241148249230881231084094205380971554964231580726500573756934737074564136576557216326542989361793616565239690548532715550858472647338911213889614002949866639479049122915025084190921108769883409509919442027741534404382307111148273312109811215537085621719600141790922022382182547131492190600224734750798167729096692277134871093750113395377998863326653743152387555077396751028582796132518871983085101501939220583912829608494125700991522545725253527177841660363714523785854317672802059337091881613504874870066592785569346624559167587466689232676100623738642568374518954468330133907888717629742107889698817020545279008046703794267756518252135947216233717671384112714976376254777601512334683668669894241147448439703714755877428284612012495708621127955224955425350669819042944948444561634260742240194780535787561722369034485809782601070410452012826500546966997385514762534808826903048458390927215744287685224024385134022531843121934461809033228391213108250979171877042849556027924882009476387520778553813709710804587171932793260284661252856875955269311568276956959440686435552625021220422002414952441150149615091086518143135584366715989328166927141386814392582836671559157430243569771707551686569884862782533679146383114219729532321302223091139744651106844943283618461454619892794837439636722771846703934356164262994641470352435755599747107742457754928285501028174783874934908093658845417923851567319584067258322223328481639903596065782649261884816371777841064114818138859640779351751995425973908687855356223059894744683230926566893330178516939507291926976952798814142251206850640154771879855559008109176054561916873954642887402540525549114869209564167478178575815454678518887614852)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1047162827299045343179076182344143140777319398543278120930331028776946601211099862038460936768,3464769507595788084429921207004343511807414274923488032571341845476012,643803781651498107510304060250,3464769507595788084429921028587488900136971757059295152525452373832671,11329998233888314621648296541858526988317144034,1904777181576552942710723320521631029547812203275945523241773689269156860077716479]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 23287112102514433011630647450028533446756958273925129819804505815115204728378581402007298352255822474924346976440805688296396795897797324045576373716614482366404544722227687106768466209959960690387531889375698639722047718538029142522843979809572548827519859191559490432811056827697566335933797193898740974975529015629905305468761561626111060091522884225749836231622947448966367266868586594176392212383805991853091263920695425329339570028921168263618724929144448927410486311800008878435483117923763119850334102916801843666723227841172002526447535171215011434235608176301778825361886862588381942247823793177392324383243965203553121839194130151275786758590569815470309087663213552232665288027466437832018434025923046506920812520757879270940425657010072560388721429073360651079903744639580752649372866178827035326377625278926766985408650607868354042482155142463018679307003623540310348023287572017819143311918852436469120264699918199578118274965842438547628087221815972137554944628520657216849097297992698339391675208778123032840829265239210848767339648963088658323689508360868156928273854850790133203854307518535867159467293769946850230938612582401014804723844250737063323224676257503494787412115565898901842274006970310188369621046512177190871397199408009317542977113731024920974959413668123963619687747614580790556476531271834379331183126483481086243444442605151083436069054880979138245605629970548500823341759444629087340837793272238220834373343069162066206028717263845412426428741975724674795161880422743450854808761351005152005673212241681753703956396166048625398417873693392611004792897787020961166796922790420260933138502890100554674767358381523836765753726176284343680526679446765889641796960100234423610700034807510807747939417492076855957851129772834543031191112676025005925291287254671340842985388529718604619990630570887405583232828238929023244170279862863150494880699235431818159491068444542314920618930290111258392147936312409935822216436716838924343284498337898169373474302213039530770432036472551566214902494446811077863158442755224250565987745260375594950767894146952660390514416597273470735866757597232522068769965980710239405079821323167659840447582872743815901048579569338866090642617361831362427389503903126181703021466409236741912505182670540328840097397132752120681516673529587104000362363331452804665772247858456139949997344082455259354429805011440688285669456710479735168991749591793033736335988319491565405844965150418615853921964296832538491284557949144528954111267463572258382880415820998252620323797111344250357698772835117403521795187151930513909413187775020371311846325035884298391301762959161023926820078509948517977781624684170508892137245483923962986070566839104374743689420823006960089553933799576027806796896288900669)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [31732093114755835900947,5709682289066254677631677231211268719076357141,51629088920224311552417912339394779895615929672722264714294308,1904777175281378343828892845257418437645993120427036497828817720618953354678252582,154185807221653764119561143222733678083077809872018440798466264070696462308540511999374379,1904777175281378343832510172512434107156956056426346692847024196000761202044253256,2934918790482843675336511601731097811311009117894951702857862972409396741018563670,127827554275129308750281541894952549280486029249719618929598778548545473262208724379808855,232516745029465129861925500927563442636568862461802456994172224235412155216984,232516745029465129861925438053762157178356615644007985623667212399089195037809,28383405307580750403678823217746942787786456958082747633711100592825218163,4040782583748739252703300105407,19489302102314626121004681146526986721057195945123448154400719789002387542211284907207,10385792160306032874743317551559881,213351479115639299944514897552012358871,422945496434477558045065840784247164777088004082234830519068964097,8578361955305428548631646465569601107768195695342226818417112899802361569177818569659852866368772,8578353776821041453646733759260620428722786204418398645687321186204271494641727636289412097324318,653316938345307320557420974179504090683836581333441760145791202671,232516745784432504435086203558826499394321609412626880376704527206709216589173,788474913790526200649330570868126953081680556492258832531063576563258278043110363885961170899958784800120,10480949485119724879386242690779553543484228916272198451610915768085940976739823605125770542986620,339106531358064871698134856528889876835379460228656599178938980019190382576144507043165842369564827997415579932644417641960039078645005322853084487230443323213373126021,70273874367892857121248049430578767830736105128165113006361883619862089162204591854406629847395481087]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 354034990775281997964179230167911767909854507789510408064414857444008794099789851276467898853252955735113727316752390383954386325611589815347212718407558619775635558471267207701138533813516844639150302394535798365621299918327742495871731798843577699267890790119514987011615205597053320389707424438972507229630057207937994650054941662299773234458029199442849400775013372577230653503583167483280437452879188507363008872874628716297297384463699846602019530482580530253998696214307488844555360710880363266540032792422543540664779225327911615464990855801976161162601025406647778451067925405714017335495925836321539166027590193534176890650842965442033679275233565672924415530797211439963514450060215245896115114124155527930052047845748328009617360641708635199434988139037174599836623229345692051268169199712105332530846567339066633652450947967901996011023609717403759750898065362747601568087944135131428518042151864079874599106927935084926232294654090480810337826619809448863632792114832521361295159568586762056749352136390738581814405336190345343754356366167443700625639518865241740490954169934284145926995724228060258321192696631489902934194130815818163171795667978530947638091168177824008275342983782441893292395470092471417478110507852542037313695912945994480821718520450707036536250269603173211343188100770551452248515566172401562058217209082717625382609951675759446866918804484610230292151885266124810408917776827305770344112137077785574582077645053489614084887409752808965445064301561901012077903980189143610355966260572041053604070222367441171530187707049110008693011254057758846001414746845589791851970769184484339988599245196841558317278669512339392832881859647363926263295361948470597172329660193869652008286558660136820314699030580178784786311401387816995629957030819834571626914229288104865863473222683852455204107841181892143194242604051419488011906350989799053011302104514943187288898495868897128800401622763133049422175249024508165490078282237317793069180890203335473905524546530899614586565895183676598624424027096163361888322551253095497434826550234517017004958453950542170241309173052070855453724711054767964243542822289680029668271825102882729249624114916720166401607356579855887240406291678576804403466803091713488599382460104692660182918846165770401441751148905619966409993536363864600656940498786334505248920900470751618503360118314793058264199683552563173200547316080925353945410528738342095523598309390701253365252579771217286923450225692392881629933074272971893420898717529170636901067053442167066846394002906546494986319835868952210522098587204813702399477668322411172126528055245398398265631575936898933309809712627893618382690478802492891746949566507647861973172987574419102493320324187905679021457738349131131063175501461654061342374216498439330915260641183822604909798193189761208516547272207004065573342563987532729)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [84413847951068529946793498251119998610,162184315222353895374032518914072786579,2047364697973504235706489508288067883644568,25962682755250377395123677681923737,1682441102953482770619957652218176937113273,84415876746691316183847136778507499339,22067737062483081221959263700825933,28383391819386522906390745628706162400938835706245031588697975830990468961,51629088956158252487878783977513764009896926458189570196289396,15603934671473354266497702661144990978426956427689149924136107744557255384123046803325,150907894869629232363822154123395178905048761055106,3070215825937757376390993786759,2282726179902256624691804070944678917410407169040784940672231430568908500125890453,28383391806224696772299602610936819306101919411080506257831440818331629508,7009756080750013111566190949694850953384102624909696983612985801786333538165748641958761794882067618360145877,513810151120622790387414998,365111831775401148487546840,1904777180582647529133492998871403553405921533442403597316306221906504681088006140,960964518623361752135583318133492993838538096848125221700924952213022419415671581530846047225920629192703]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 12558724615052122010193723322481745603793961133062539052565583938529215421892151433546424296893526696962903595940125676896690582985561172502297234616026257636838818999292725874783838413607182966876558316994432261838112495800914480463588207704711025737433818752536581732432913373130611614925741479625327301364501497289824985726313439128421199097665491021081586301257332639685658144063667222589099956693249518108577640942829578798372381323349566472375523491980245548678801427586126016611691649298153806280024958828747470097149746650621132675819222150237793371328242121980056723351240848684033113458456101692248247201390915413669169383477458157374261404632316554922799960632911910449939968156031445455724435607050606053215158068133501448362522216981430522933091232659997305594305523883948173893550807849306425079936761019199406912240770968714604539341443601996619689418859287359127874860198162569893159799725071439086833897232884930094800231826775593138781562446227269948057377815346904853796133620262750849588951791863431401591747327152601002308614409950739509320605359168381885717928074828119910682794085884740974965641246026337750798985751418884776375384740966601286487319088462799176123948659417536306336953356513977141875907103588772789639004219080571254335427926707608739545519828567080451070163431031949956579731820121291699504870196107331638404399467429754605682653982163012282250028571816778521793234863145954841225926566738294103980155901792780928770540747739079970343954450475657330840893343075523780130837309703168971734191850143859352043858149846715483559270536976572330548842175603693816970072213686522458048374007921496314745928289776861907270794608977008284554797566932095657419386434147705902807074676725731674478147586175406628642683595209346146519117442280849772143666580213881534229348708477506523458519339662427919889762211426591122979957979499636437192412990017322497571645030053584435983584473626653726897784163148047327539944450178444503513909828974295627681198798177132013010026034203786266914478003167796348560558723904986810367793685673201983227472801558889426954330870281207850277215030604683712603150149257285745310776440590815143397277811203868921687073840514616226928708491016335711706528369693104800680300400187824667132315652336360760124739739776397140265760745501150265245087204932070682149818179554945697127903207149903470196503652757033567555438615958908784655990634470800549033337050136744698597228571650494484287316744933758945267636884800880776656059322925155874068884313786894872608755549879175642725599447408177226295782362407002183137358069159682915234390607461306392214256857172118736439199208342095909619773844760028686646622615083085223566345811615415546411393429469722796360428337703125130722668344883792058491849054998197281628854501801366330567416826963607468550515184388452967037422152404247811997431031321604)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [3977015078900074940478374851040496346526494908733985702571440227891280,232516745029465129861925444040072863685734968768560339676627463530625250768977,5709518932262241315602464264299583217519507558,6302379018582069248632577669385710673645003497919352846455,15603934619905051392646293402813419470467914072308446828334186379822857740856215091320,8631398053891992166236053348133725902372215066557149296765,159159039585802290684462706475815053154272767399393543361930814062938565551519166332942465,422945495355570764990973645267521605276293668606445540409256884359,3464769509201647221893664870236833523456254365177816789663276092799121,3464769505586845884729009450322309763559675000565976223537485004585106,631603954388920033909855359428586725718165,28558900509164714169720502517020823,374784271350003903954630815,232516745622661302084318209667442953968950400415209255659267457232031976437920,2248670961509874850176664857702510758213801,1682441102953433246973609510936048454351018,28383405307591999215193917769986117120666744596642425018055293727893534898,28383391821034237910790100259602623389214713053214860477102849085844404405,15603934619905051392646298626293901416227129420544197609187648752125811617813284206797,85080896343200216404954926918962821327,3464771155710540820761575947419742389006763804977699384532118994335955,15603934652472680797056413096829299466779391399772610998819513485559596249787789129943,3464769507594709177634674594694871430466054655338760342314171216345304,30992789678531565876379096182634716,37486918606071883741406,232516745690072690297129473370582459017360489345115513798864675075449814956256,3783299521305122723869572937954,374784418815867903013009642,20609344882262342339394971699525870,6302379007255431559318080053307153220093810095585875638511,6302379020408946295296206317140316714540357272489268525296,6302379016024441383303497562529262216391508213521470896369,6302379018216693839299851939834789465465932743005369710834,36750166096499361036531,308307963849053923833493748,308310325320560923475392757,301054999191141123334387958,425564321925098646422993143,1257880076069948437562737539320,3723869934872273476860874766585,1267796893239991584389442713850,3169263123504034425896656484603,10385802025136883935279261779671293,10304672454427731124352693495118078,232516745029465129861925515886763986754908452222872650413505755555835678963967,1904777181576499016242803491440064718713333877074330305496192149316578982493075712,1904777181576202390999840971338520775679833604223017795074239300119806524615735553,10385851542738455350496850518915331,10385851542738455350496855082744068,26043881727983312981501561618970885,85080895838114635157125884663571364102,249922448483093774197918239283424672007,691528878591938620259518656872487829780744,127827432650824119955921428213203755822461159281747511775918255384087600788050630052591881,696982702518977619131554366400334152907018,658865096222756314784053004264524372424972,18821509670612031752876116116203524655034946792026016822241914563161239698705295227149,1556448677080296204099927756323492762155926314246684119750243003032001287893683970273180367118,153551436710386915750328625,1257893374253964196285978589491,4090226434055945436083524843829,10385792179651207171816620146735415,10385792168765562006875540051245369,7850815194895731525790035860021832720237738299,2416720116099134412842527734076,2466237717670549623838492703037,307089591692840209402739006,1904777175281459226964726433068869488050073162275504485767757075230543812473305412,297428074212398826846370118,25962752021863400147132927417268557,290166991725762402598533455,1904777181576202391000242754901415818013222821933738804602882668514172718407399760,307103758792315214134688081,1254941988854872153333524753541795925525706208966682069746729759588796619699513967964150741332,15603934671475121720166217570035933274062003711694339616383681078275158554745615858007,15603934619905051392646295612770117011123786293976243694291201399238998454137876855134,3496097431305362715747455646047,3733781917667456045622030252386,10385792121617012428144619381635429,102809362418578381486961251408287532196830465386340839601696292528732588897439483250703152739311040870,137394891865125884497274740730019851660523482167656,18421112516688894822164840085714179127134566761,5761904681147712485151788887926577114467518625334821769962411246516669125348819391396349970573182674802751971,422945496728716701891316501591046476065662869665815126139535800804,1747775317402243528438263152520750368700909,51629088959148484837857811346778744727448528077214040284117486,1904777181576552870306513929646866134229769698416994194374143844086237931361810941,92816059547856733547481489948794764652678161775103]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 371147278289971314502068331543594761439742191087283431803447928640646235666663150357380137265767316801550503678338471620079644895044839234909912770906871734471042147011104550845610597973315154830715402620936977334024776390980418531702914057613489125695481648513281755449011176618422885601629772305609982326894223685529378612132346338727185247153160827381130368826705753908017511194170010573450548186901739979084891309742930379063330572014638340909891176060892213644378717369692203995740343037420969037090915171779994544459958004011810191513534659488184330301560116170660672213615427563265994331277018530137971406701473969692924356484858767521612228518524205759221639983799228654780129011372255279840784245161661046977036341396452372928604836233400424007036196328932424084416398393710806554658605557384003014055558704884272131855089329324301887836769403652417729147543675230291448457418448000463743261810127728366916876639096247922021676507981646538989377312611354502499756102496396693133273675096420751817212200368599604316856395091042282125995358339320016724745177701001896372181586823942884387450658236415634838821125651410197619500861534910540951208579807474733461402061075339346654152507431428461096744363750370736788588156810726592625488535657773720246436370907629704918069138162131783559359139697990413160776572453238971542012867460228048572098183122935614601741140027128536729417835862022884724878386218147204642906211260312916263715850239771058215842390804612958758395773704534458674045037747216713365935844481652409379375810978840964069167174144447514292523045601494640085587251241951334024711648200082847234647631377019865779871885264896139636514258412737401963133115084928074143718963348633224787224715756013763208026904396021075794759971298993029735354132086710544382423382975252164212222727119604502362303532869449743916469791063471010160487495329778995846887727921715388028756259004709647345418800002748964749300158160150973325041969106329625196646780812863865749328346074302447213860604015576833216563165090246023659181585463641568645671222237811082875646626518982149981893141975857010596186445452478690073190513772034833925837489607641296622573967195942930894239729193712323879313845985602360569298000771000738477744466298763095338941426652608153438908494125701444394219888515313082475248334083496873730340450809664291817371717582393355966922631738346839586602017136219855463497453119456558683557238234110127800940165026008122015098790975643720779891433411242630227407536112283669168005402165501209557732092618490391223206788826646013568357427270647296116182567279857231484979611869170841584642929644247090226617878669911826037875772550811388098664362734959339200997192602630226265568713453358583555204701423379460344486059123333791587602474925336984099814749391132398380478678209634103999935196001072206662219356760149423443267468942145533268017181719255844174865805628281240052107443424624133598077294799314257134607611273027747404802818522298048873388978993014638450135148368600971280529015151081259622745537901858783286033711861558673658626631284696481272180566297037680832287197939016738449392348589413040889750323055379662743531612820254728870264304094407080298488349181412695205365618186547948045748008)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [10705185347091947133866422845811307700389165613,28383391727229630110098327749946709306221622699296559712383544625434147374,13827975677488480136914958994557705413433309915,6302379002505105212194985781412130958523742810900339276651,22717259503954093552173531802123117,1904777175281378343828893875262045541884353770833801950736051091811167357238459246,10385851604394557576544077440924527,3723878398533872721526152510321,308310325320560923475491698,3464771155711717947967643242205786641232535840528223890820418409249652,299838987155334721877457781,336095397918854265183124343,70455412472758985807693058785398700920,232516745730501088752503930058995492547554788104375056793548998211682337471354,24340010752750362258767647353650044,28383391821034237910790100259602623383897557483089546879781689493847718786,28383391821034237003522807782222376503438871443845425561077358907626535814,299849023030805142542400391,280497946802668891463138184,1904777175281378343828892943376050284483184252041491959105068295694029505454816138,307089591692866605199047563,127827432406262181008558442138066432677012691175120971000793206233543212854266573128612748,232516745460840732386015666595975757850530346582938433667237989947341099940749,29856974723800339592255804840262542,3783299521305122776650426039185,15603934619905051392646291996154071632560035627245636874021606231713956782024639527827,307103758792297621411773332,3464769497952835706801306087851289874571908814222264791348585767123861,14052044662656091085446074531999123526212633923754348012600161313581900515516411622457341986945951,28383418787558704686029680784096687298349691297603507267978448056936741792,295009779797226820886707105,10304662521888474695974738365692840,383170292175554483747653374970550822780598038802742196,305893801810840989211933621,28383391806215857583183253914231020513945964999796636470172580406572792760,232516745029465129861999165479444918184967205288387172100515728368833049410516,127827432406262181008558478345394559572953801002005353176857031179238491947458321684052963,232516745730501088551538564879721517175137628163319707837477924627067408661480,1904777181466124928757864909050902098411347026487409368823717827995940449449589759]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 1280821992242521776718858370607369917070989275769269722582239828823143750266870693206253676563895598917957195370530056304358892413754641521029318454521299326782605098775178222998530329810389573080757677062644231872637600995776389005439478008231644809448627688459718867659976390224090352723867994520963427228221081200201758069098785246485164553386212622260320147588729590446320375603977171891109401405357754538194862420894644566759458260990233793571211777980305671633339622221377762471502013119433392011072111414357837720938118935342681433478840819925997787520569752723367005621474783270676436647373762260351679385989349338967052504002827372203725735500341345694254609623054386611657454467037857083520544812818804044486787327881395778047832299464190659629764094837406201259842597130704529614554226740845401383611789603649105022869364739774213261543356494051473078332774382357530745133447069634162620658675217026682005437086729273328339636261596845663993340513607782817532208206781678574915668927772983469562889695500685440594713969334115990836872033768705316430995002504000966032291724120381286737372999400723333139070371914240603831924674405724893138023603763067167407070630660253581699228522552854954182830348608989674525824047437206905411843742098783643747465807129529036025732728438449061994300009309621292789753895356817298512659404874979964478158967539111619293040563746168448011715318792262408043942964454798633457386879075642452459379768937191541676542402212231734711268850680174938987014489989200122621239285275969228134421089195610385112524966698978146235694669375700140876112594282155466447490364178891443192567859873945639640932544365122064509926724674988463938346990114660974605066904466516703378419154675328754697248180589232138288057442774822215890174303567095893105096337922570056338526723313160407649293844298469115712980383732261934873168306091323110605181148933599391743715596607324706305809888494926991368176204239810952811805592298164520798980182481780154617501159011716991457371523539000024246852503800509746305522555793843949587876375081261784239091862762067156824968584309260045496496545477673212796868653976944924863236745537208936816394741846443092777961929000826595268286944287536220227478999200154341213633828823461059439334033553122445107276594695099396472873716378136100758264257345413976943781119586956556708405481251097809462957022611898416807973556021121436118051722336515810618718073471521665341414575504894269101686069608137549418415478287543993630219470565877171291230623193572035670910501142762498176833603241381379252182317681129161166899978280930028101913052342602801263305047732769231936032320969102123903748652095780402876828279842355117466954018704881606587075991061596533196080853369647291906634707803991753902951430792281808678428671911768621442392591309550619990455410909495936468825671633515515588331184005450119723972599060103610212474092423558722633812783403497366368249865238930598661287463780073531282)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [25962752021863400147132927417269325,232516745797930578118832131342643390680683613654298896826131894120624331603049,232516856279701507306936919799782732266538527290761607973301224948700103490791,1904778086643314747858427246999822335336751535096867527659288972209129493990653298,422945495355570764990706036325139318928233654593855466857185590683,301058836564314606005337523,1904778086644015792047854111308445373627897383735388726969990627708187112555593144,51629088788521821898225098277052504003793075794043903784435172,1236231261293539832313176772345211210853254959723199979,1257893369531489613824693943794,3464769497952835706806056681850854330314965322324128613136813268057588,425574947808184233476799989,23319422840687685451255,29856974723799454148540266781785593,1307904924239146329565350690437166173562212988780261803305360703118905637514771619573364112895]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 278558076334016073579785546171140775330174357715538207173395554474338991707033546052282538158325300658908340072596703702232125473964281207960615519241284286502837716261318086418717482403304624153342046712289234629079183564737694825488602663427167703107152309485943548536508324250044176771797639102188031047308850604161363390612285589271493387709060897824723169235097958864998936965869662360575118534044338726475420166134105951487759823426925989624193646387312607515595885677639498673456288123735126766128761875395518740087985332640075308130985741382097935248449714992470171723336848572461482717369826862921014354604111380297570407603733542013231244324649431744423811314107779655867709984526908296208440007895095028911472211882775398675571997799333243123106250671576733145151761596863338743357120152078011962132641624900095929461061648363249123572289911954080086675288182605365511090496312315224175554712197627926804919097174537904162901417082638114754843030032222385244444491518395034004031032030956089348487810003718483819781845982057490197420387399172187106164213331576286237454895973331264598624500216396535915662842062571950200265823470579131183955308392255029595534812773969615961079853176012900409452283574606496152160598680792159202951703623310611728770551289885026571715314614790078040640905099905063768437477747985212191762942243968037452315669730472138573956377873466266443060432592099861167777567186418281916497493557301567629484939577256101079992273248612117939129260053855161306525298091117851390446925907023106466573763743655202570226423901835193094793948430138346660421005130667523250975155219959187406307872425084818486608494001894452066499208076284561809531636194229432715702781448019185254848478794470483540977529181908996332340315832123406186898741173180573388762177001254163650204247459200305406741737411822710669241214192350251892308354837500885980349929748523861593223020799308511778472586539883637367215976741889897531917342820646704314004664628901443790644151566559116181678369509209746283967388040801763791220722531171117751668828317275932900361335142357482905561729750334486041634739658065171708292632890675400779779319093438041805683888667858783639195028201897810350022235065687193725988502088008249605672849203810927694607927262373582335863250177993743070495507186338939031766181917918870539109124501122091842742557724634707666823259459961855184279378606210360621361143917143634664913941797402276723138868839898525198051251475803868795876819517730659508184677790222480035787756631525758966792100358481343763393905320949155132703967761752961579957557597485745885347802183647137134952360410628666822908675817899148624580627761438142695077313371114059886972279429162330003409598452381089031777136827581150743670562717493963580169293030342067370326089500289250689316830451435347114665706484)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [256315592190391944733572608,3179143669062061910571241389570,19797890041791246993900453969018371,15603934619905051392646290992136603930486245392723902291267806976568389691808510262802,28558900509164714061609924083760660,3464769509202824304185959526771758512246179162543948548543154876235552,2971186667128732985183248465698,3080108465919231488579311451939,631607277945756658586032111525663819480870,33751187473852994732888147575357234,104452971084248710666339940786361407347586200297124378346844519698917123604407245451970308176731062113,15603934619905051392646298626293925369875017215854828673566141931742659534478553333616,51629088788521821898295877006775910774926043898122264384552825,6302379002505105212194320923124095654022239433154639085439,2416735833167969238118171852672,422945496140238414198815087399374699516541827265830001787546812390,2228535090779595582482363760616,6302379016024441383303496182424181565332912998259838861289,22717497199323296941325680724164587,148886355209184632978033351446896033782,28383391727229630110149224911760265534416033029628876234010741735069827071]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 922746528783675467697267455669458987270745604252004708980354194195555655638940973390365651674451606236130428226027740812055985380515901602667725479217738337447988792592258997516618307652601717084303430080021729996298778847782477945639119590034546548092717497807596911291227262550330783062899378616632493726461045254334253073565710992560596433400383026841550170918981864750919258340165360673239385944033166663732818430846695608276403351392773445989195178375135813246066231182513501647640630737622694996742326410058964653588707950099780152449899698074516980981478711786054724476844909214202548857692737790680796954105752970763866606174368951974006708796359112631732773916669642123537323137160909433354232943102092978644300557658087699839071390689448997402952827041820078485171167218328525436022871306391813528297234593729875101808913343723738445630666390053863693525900324264170558265898581754322013140543597240949118546290603126879965634011157100783443694540047616522881253198030994080351732136786468133296549150423936902137187997475809537000912877275678785987202649073188285605998360237052115967684092370173042007341686895043996456382322365206169909906230019395341996978636505803940541827520714684191940983615124747775944764138270412138133507650939242540813323272969710729132760991583203925826217672018279105510769484063738155992444179907760501862539736842373434106173004742563889476458299630998480361123000587526150864548009253902405902037868395925626502981388669930437064840502106498192777900308121912180271109756968628969557063782961418712480704745908282987751350428485108534137949552260876263643339781990601274487132733017643383936099145547347242419870994673343730736781143756709485127349090569927139989797660295225951847482916164596070140991104419757728901035815762142983959612720432829122694429502167434457905799636956980350777053848274500904345289180507733215304841758312236674699921051519867488445205255966357980273148998150905354982622561187167416185928699258165276293379771763645731518637347897538541068174871261385127138834064316309465098343910745003083057761569700160390561295731057597528855660669300265784367344178697194383953745419505678938192931638524834838906814138555780490145087784956703281503519543192517248574179976931046041524087592435643305155922430917869828750781531782090201985580756222418334956760887055003459879667925627761464847346320157662207450699485750091280928993241884470821458355271090985588737935176714181992370586358609716584484872724426424508833692814005199288555466357970266088154809071813624004131131411454778743480565992786755467363159650680712114386588770389788625030292760998516433726265303183410998862011165719932058874027465723381335311159634095167369415561272601872240545346332583611426723096736035182517108609474804226838437386685088974030933914230722077752243169539194056258983891667122786025885276896802965303021220032678718)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [25962682755250377431154673724080129,51629088788521821898279545449846108267606647289288996076568632,51629088788521821898279545449846108267606647289288996076568708,6302379002505105212185680941151493700848364687262816845957,769333374329236476096640590368810380852858376807497901,3050387023758976494331505852591,3050406367900273920504092868785,6302379018582069248632576289280630022586408282657720811807,232141652194122239212699956,422945496262838057468086266876025179997648442320580760491623629109,6302379007255431559318078673202072569035214880324243603766,6302379020408946295296204937035236063481762057227636490551,6302379018216693839299850559729708814407337527743737676088,646734920116022496388801097449274688663905637870907440691591397693,659898956574592144726040850909733492703767524795976079598380269886,666480974803876968894660727639962894723698468258510399051774705983,673062993033161793063280604370192296743629411721044718505169142080,653316938345307320557420974179504090683836581333441760144985833793,127827432406262181008558435557253676674536453903527821292233425106574736603091923107987778,232516745029465129861925456021829509476470213803842800189568497096823740186948,673062993033161793063280604394118887485204886100744306031357149509,232516745029465129861925456021829509416576529217231905501934004983063890018630,232516745029465129861925456026214549660801507362104235055840221027146897736007,45058064921346753240080885381218542029409056474085979425779162709738045768,232516745029465129861925521882573918687054903666235589689459361793355390304585,28383391727229630110098322267754446368718126565390502650590580754990154058,290166990302589734903628107,232516745029465129861925408126959263242576202641783686414192907189212586066252,1904777175281378343828893507418227174209446569088896935338281420805541803483644237,28383391727229630110098330307931386558478219526009588458097070027687510350,769333374329236476096640729025348926065004686538097128,187012236982944625374109668952951687509307374156424905624583416381908800575800752112189937,696969406425897053925368457537443566371315,28383391727229630110098324461211344080206063836703746323219884282659914230,28383391727229630110098320806609659076604802002803267405187173007422013943,28383391727229630110098320805985200095432840884001195800439948880451355128,671417488475840587021125635212227854829279169141467902851538665977,653316938345307320557420974204096999274469074619498524354703966714,651671433787986114515266005024198429319223910183531510564708598267,659898956574592144726040850936985181844137589511699409881451643388,640152901886737672220181220746296975784344759124096451521268335101,646734920116022496388801097476526377804275702586630770974662771198,28383391727229630110098327749946709306221784968481745238546431686376079871]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 181600418902696034489414728763760130238622607039600511576408354674957157958956374001730302925408941184798999550139002691210553709428066834795056529241801540005669906946503269525471712577162946072027278980651441857645753782912720653841992166662482934897367359674350687443202459042009239328273661768462845680255653522140187619375410668690704894653949599622927483211843590231617113965381547772799612129437323778876930423271970388073412837183869917877949679057650023867229881006908126685874188939387879211912211160289922521318008230358368098355874794011694489380349662018452558975626340028997794043618384367926483963823653098106697690678211858283975357988991146020235901762185655312539278447009845857078330610985526864291711030756911874076540597015020698774704724633809389195390937945279074467944845005846490361428266054384228002097674360248423119517482007321813991501599850746542920713404805558595848782639985467926768965924282985452562933335517349411736704991899542133765483623147011753530189583857199728137747299672736873273181255622889709609870150472159726499219236901041921604426991709091131126383463671191100211283539895724169421233836933742865186102258417583871766398553783572380721263386708246928999022911727093031118059353658682442621699210688341709095728504460743757118172107195489955227296358611576941460152221757688800250338848597185408230747988240138139491410714368378817887308701853410507849657451390749780576121239872320137236415911922283029718737883478252700216738049939597345394651486421708069490258842691772404815321615004116491959660544315834863141175750671011517989040259392910748174245120677582938733311249883273909530181563546482852815379435131945056999408250062671087193398624584654705351298824195318240793897811644646397213330609681547500267378497226339911598584463773040697465582863845966982223783115144695248292018765497820450575028738561596319235817895893099836555838893454807691719644322070412073528337082501139264358125532664053561315948629911073976646732246135447293448862512648297507451336313805811006273824590196454176959244564441468552874170380164958558814332515708259220600911528257436797824378244798097705683277912998173235593703742139366280455577820891331458863899547246449072764179377386618805559229087572697562076987419047459975157982392412333828492119365888987091321563948293825799039220214910093716912600154033784888867007396874225656977981024757665686824843148049969592993657677491811103855097519220194357863499012028203374954414460378851472729474899548066005710565879806879803537224072441372012242471122913644046103408079471880683636299544804437362687418595067786614045849127145002111576923034963037568086422129388331681265040624152412379735108758953787836805259085271910846768714447908729650620298577860090220258873263773590213768110062383578610710433961388478130836325463171425239056744495829416931528777137744823865318993895191724310255069676132569502916003737800981350680496334991767843947437484016196706972580077720185709267258836461579018189936633736350110420736019900830031293465640)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [3464769497952835706799112274163408023131770159963230654432310574629376,4327494385573033257809046047514797378019338629801256341032222589895170,28383391727229630110098322268289724147167448131682047523626255188567933443,28383391727229630110098327749456152814843212681393575226618609829122064901,28383391727229630110098322268289664253482861520787359889134141428717765126,2297547567213382782333510268091250567973923595328017233092289681957769003531387399,422945495355570764990126048146654900547233377036922767031372005897,28383391727229630110098322268825018269140646705263740794091230418214765066,79549735569822523744539307255309537519471669068274793679077899,5500252065594086088877061203762029056324347698404902489605720043864590,28383391727229630110098330307931315777752057977133023488024738211084288527,28383391727229630110098316421658694064312331258085029355197852842905977361,232516745029465129861925476979764059351739083140734473460115135482963585581586,232516745029465129861925408126228021774846617666252369936703935843088010986004,19489302102314626121004681146698686086568429828139520720860795957555870077029308088854,3464769497952835706799112586417396945364105079601072114240797323215383,1556470559302698234712182593142411222272905711786232369166930748283923211224227410862672069145,422945495355570764990126010029712893428894161960169005315582247453,1904777179367346984158074005976555703848349552017653021430852243824826815206965822,28383405307592000392180425439539724856755782308559034715819107846972162630,2416734624242149630103517413960,85080895838114635157125880259350741578,232516745029465129861925456024022520250374080298089038838992863390962109301325,23041896886558697577210145881342543,691534197045691902557500215365945674449511,10480949506504867330679959380228499617392778449844474340116358823039990574329855019078886414533227,208713946784002256839533280177427563117,28383391727229630110098320806609659076604802002803268290738996931065725551,696970071039894946382862043457019874263675,1904777175281378343828893875280020187287533881716827118359409506854538463566283424,5338492385591182250109059113196357786880002274636674220497567543640738,3109834742898240070094595474084,19489302102314626121004681146698686091684934400528798649469618872286128954067527713501,28383391727229630110098320805672956992887569429755900839432063419265729281,7009756080748511229354933924597409356356482838672257813808546706376507049965607658792648759549703152648930060,3169280048465509030704834200335,10304424798714567733427097402393498,6302379009813059424647158780246695166405337513228774589339,187009140824699682501816371601830782668608072330260958290994192666254042167650859064902560,6302379002505105212185680942023010742650521947513782453153,3050356800613450082207563695011,28383391821032831447682515181443976427329920025236709260047956470307668901,232516856279795314124449172676824925477845750850674307708466744548629821703095,2282726179902256639499939016046806680135624628316035032599658385114611983246607296,824296338995803894531383123491588402954198804374340997640423231209796369346477419658531186136429924107210,212686865038479993719997040110624752589,1904778086644083186978007727373234021431339095877300460131939221791440444693857256,34460780588938447948703308969681062913679291088407340081626649083442519462249660384830702626267022329579238850363603225986047]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 901937437942773261842878207578142651146065076718385412252983616995111224120519964726660181459991184201949676120305525454350567003435311534206849223327353758124294758731716066856346631771351291745131898584273915343095035127985059284933679924478269443531736548837971198358020400721672858812829012402384917951129932655859383636347486695399379721400886603174537678817091102062576030922370328123317094274037421365060906580180036520947743656432667741788915669830616287880063931681192519760725564330153378754825778013660349531065384670434856600062184507703099699607635521394263570889851416914388017734874112699243940967120749519300480120112119994245878931407810850423897461411613565743150762123012807248566450546229023264270893515408277002807209087343681923401324968204376282975684322390669006638869444094420438609593284360371473086003011824160852831181190103210449906621058036252683361900259971765319691002952825092107186541784713175354378514072091859063850242071957067110224133170989502387329876293044304226637306174191397349362441538910066089358313489428789745383992033558953202797100544089627212943659130363888933555072321210135057981793523636559219467210165775913376307717611956940712959828598675072681147266814325411389417645710376829003255263164992804868134464265947626910909907572580527117679195383860903241587553757312298070725868367200407632567358566057373169159281812106637148644627086644314907656750210667768358045204162164008339819898730766091039099763901073593143620275339211485023269832159950455168204900746094503977234267163053875495192961034711823583617975759934472273673438895567699133117937669491229320227534214718252219775710770126219006202195942765104231544946456050591524599216447250400096673790938106679757174690747439719477045720030228585242089780915215994990563267284808073801692337750348508599175144714243572813821686586481662994103998899549852982644066511796462300528577658592632678400240766273495535599086629827733135237859666505835245517818384722040089785658573002504466688836118547629023284343440152689804998022262993346449768801924851832091531802812767853566529524275371320304345865478963245150414763839881543108039210851695826011397075939584639563203611395421073983232945608689947294740332176485525761959864058328427829039209499096636881721508550393256340678567052341990229690799851092968083257540918088216298674252210569980819589733840206124274879419835526342975006070657398912953803156020139089313692483329810623929476795679623873099326517618512302829805382257249720080789987947077068590391004930502677014948591479172246852749318373948210304229812945356894533305409728509827213050080307480872666139718246534542145056289807490453301940333761397006179762347554684023562147408244571762264153905341043349162293998690610705647998246556063927222827598381859808347162926194951372009705399264007493247787286570793966131562699814267920622894683069947514388600602230881419793289045786892778753634420230456627513364488707767664459065723258784)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [3464771155711938597377532058218725501994648380998287389595329000031458,15603942085782034414456236610710872165492668112442457053582251410955948369996529190128,28383391812803500929390360018373733611314191576862991794616587346087167241,422945697718682627936285773928169780181646180701892425653423097137,2379065198036453383911704241540366954417317782442420447988705700759481551858484551,92816415837112844481319630132886560473772226168300,422945697718682638167243261047465771508688423956092521243755857405,1383056423088063533014743519634677864252927]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 54328105254984787513665881748867913843673696175828132322904139284039075795219749912794373075465776154668784204974633991095396078448766799309746924861984282638687320305780893465480969121693004017356617201612897771070033997083965773306611876792371263050127847902067511747450365412051684647136098471852878454794989367913165223440324524908537475825642290671739190346899445757126750169228524624461572083145282773324638275829264558989341018824282778200432458139196480571542655977158169642694651674464743761411226837219513380797711922715381256129475803938353177338648296762251329306792463399417824688341097777263253008130991724377928305552105993139210191728112803030398357865802519157718431072376049235192000301908189745492964648852827964139624277938852601626141720625717370884010466053739150781543719275067452802928268512694376667951774956213311004825894085905321569946927822230292774713156577063685419035258972299575608911380804513582040469878110137088500119934911605416395437681275524576644447551059298158473576565865088292218655586408163655597344442708555291021539419565468458352563767124471095664603740052569387215104085283555548746164151159935913549459986640403079581538095496334421632251296646116725023908734317494236983717375024598014828001242452162951491426666891705787595980336178144975111320112466516696039073918785382953844610196350785585532507201764407204846939480331696932021592986967409200314110425096403269150793306771232953344017252187988475376285786095644540090876461623228882592765833708547464486244303012196382150984808071481935937352286894972356262194055627415913876483254237625553225922960015916676549296798959832035967331915224299095225603319181417886513265519129864871075696590639558538120057731395414440433033677078866244240866041000866319594677170467679512835444692209597801449868417002724775263104126414160446561563803250919899809323545930177866499199275647154293177221496593584564954106056390329593406417848461689144756745282874463015410448358918823614586954357908413664120560239966510249484677832754060152048504104989867322073052051756964436273202566548957311558197128121124833668693623552511584730189598952338749355816835588678688632633143598672840480741904930435899115643230179864412557252540180159651380096028712737018538478666585028484236551896415295173713581687664752518838457369368517030444613260120361016425671376640388889383543844675525041606683367085750802215720666201869610203319293292543109413789921763104132529008281161568104206091894824118260720647470472642054088503792534678215956828503488156706474435864423697570775273476065328437935746338423337400656401481069441947622214059055452347403490867901859259769732900937616574169310208255046358980210249028746372530538713753724794962660929519603780056561114358908066179389148764473429297626134304456897996648536058727891501)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [51629113491050125480503634511985573694743606903913487614789169,577623728708531842618292391781865967454630731514297086430949819954,51629113491036606144332514700468160685538941189921051000096307,6302379002505105212185680942023010742650521947513782453812,33059411797997385598517,232516745029465129861925521884767018571368802207220495295828146960576247940681,150907136388371561561667086467921290387359150130762,3783299521305050683868794799691,24339961177118580614623372737955404,3464769509202579074970790901318000175161722643776051703507823545468497,6302379002505105212185680942023010742650521947513782453849,276876482852898336198149723,372364058581574206751163996,280504588657459513487672925,6302379002505105212185680942023010742650521947513782453854,4120018002179320646104241587807,1257864355311836881521593861728,3464769497952835706799112586417396945526374264786598421243043655894625,77100497796108037216498384104569226851,85079273245348761317871070309357373028,232516856279701507306936919799782999919037052624129336872324188372988293203557,29856974740725743986933940524140135,12282972618871505073558196921529540003220016236515993332607255390723736952319776476999844603512428,3070244840157428127490381039214,84415065212564653396971846764115838580,109625290238385477457649492281969434623558860064386,45097228993796704370522030494570245992119172044532980932519539922874031109146655106639383670240457006474900719237,46773717306586240529583034647882011863333064165061,10304583255039596334212659381978841,301058541290275639657809627,232516745029465129861925408126228021774846617666232560477780846542077003187938,2080014540567569833150925644613477519574755,25962603507745050016952017342154468,51629088788521821898241431830097465124252273216701974512060195,212686865038479993867570992698153223972,51629088902273418227173428519796229742607681640225615628912423,2379065198036453383911704315183960167916197177457159259015167034839337070859437888,1222349413233097913942075971487767373764893515333828883490431176353919734550382481241443059525,3464769497952835706800209961487158142145210707636128638272842878469966,422945898585992037106428783074620299348544237330112275029441824591,28383391727229630110107320004770435697329517635701916471350840650026108756,3464769509001589180881204804168158182517635010018276237121765866653526,51629088959155427327501502822013194353133595835989424184674136,422945496728716701891316425365799522253173232732132075578032146271,15603934669664213610150508942576569648111008140426718701883535978382169989121632421799,15603934669664213677588224223993211918631612913022168783402467568560203212785395353596,12668200900629217738088312610752492696932763647]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 7945739577151222273819028206907047424847392502684095452950664836016977080113781819491806739399224704382650740808511327435587476167765513171380237700288275354007017400189540207304199710436836122182806330328465277715468556611899507421523971018722853247251114940231655810203576185400180658750578930895455090704990505606310850356885101097820841461955163093092464839755172606705318147738905907016209865820044973921318315201364850891796925104220255391475446209890907433582627853386265137684913829048784587070558661836800162697687699824878410449957871669945785803102510900925351921053989627970318598193491941430929040434442715957633193164470787659925850748939645643558017572238022105267210035964461924495589626721378187275404164684923354928164903309335881474536221244490802896940761808122425330019002127817477363686237144551756043883497874681373156346771659869914632779756165750754241694733271140784284428209460896291573303705617162782156698876758079842809105938423359816345346707921866072562536477210772442974931622586011990743750302406102468741326845645674399219315245442925751191401614973831279669679480028926811593627957825922342114349285837653632289352512020181325486074199634683622506721387521712811331033630916034554380871585227938776093593949229705488335366440005916362028970132663743209367297315064942242893074702349033225150501343990987217047021159508939672330005433252686183912904188344052042018140212821990421013574732242115083236499218752253845853384661644346939820807737018836817267470786852376849346509493121089893639414348110217358210935267442177977526793383867485580993642869166973229021609346763975244901909724457236580452336902067126886972800908052702836651433283765017357401601341458863173655725475937217902481972560461954528088109294909388446786865331504785536746128630021639442698561104746887768476559758141566338483567333160160749002641343449264459940541527868550656540745073667899208254697788052876741776088658234556861507148960611706658251494374057455907212605421308822925690979181020867997428051557502296675232265264977398830615214385465537293190004932886340408160698574924628028097525393669719044548506860697311459152638536054778626800198250059300157722359407409651651917854999054126285553761689051423467972150462176405554653932952901731760986461850049233010975656458966184582653623716855508941040358223666182418965457188991382088041526963730574068557306493079404500693787307889114340416348196676535313656262875342744558608943197374165214443350878469767940809829362301609189941396801689949745029762509927338928059392839501885913637086090648768411819231461046918090272668313028246436428675338468047554157574888652508968109323915613988390648292041073582162869761883999649614559086720773394115781008710995198423586182047902809576225228240726499138760317638603915033169574455365562800328827467280556685151197716565719027325455269589127434934683403395380591316171149304941159835713882095142193518181530515268802709131503175356577233545085100500501764365739025073135531381379027088664349532827258722078052922094766600263584388382780843888608937604)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [141255403074999311423521204767903425487195324110746960072591899986255909359407555825715224,51629113491036606144332514700468160685538941189921051000096979,3464769497952835706800209961519824587351820854539661378159006616177017,422945697718571877534371976779729313848353770337095602935855597957,6302379022601198751292559558630906159121238060927095327193,1677075682668208464557948565369922405452255,51629088914247501320231477716884004709337934601453563001358816,3464769509403446339487746001252471126361847294385048281458091326622177,85078461948960988030855354577700211171,422945495355570764990126178809102272216479581857522370347335961070,51629088923230987133916070788209952417836858886677788527348207,28383391727229630110107320005885445702762464751730380337725423456524978687]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 232343614620635532548844339154683597286901215980324973530175746628094883408432557630427505079461615162943949344204790879870450532345241872236746360088320353938475009529604200938254534524210886723289457845671903784240989124424145315568904830408007396664226481921620359383584677004713811019922843324392167933168688469498619397782141668457326036414199954812941861921686096958686981764069713823125277517202883680552778827378608811269363171351656423846672271954858870643204381494068837758089604768236943818987759670344656361588729512347515263329202806543583337162107737313803712930238772987253313772070813561618879463140902003491311265148004461791606554026643786929632233861679287189989816798969595551331889475975579335926048192292257158944420119578056024848842280583567927614707684135560732918397203168288890709412865659441629273412541543408126530767287451056726410881819417351086956391889668473290312609958136003397883086352959426493703657320609275353809953658220278171556442695353460750824151231420365325199932875484324600781299527443234347415527324682877696597292190731421486708551825178845309663141438937934669269859467688948193834553798276122419023767745044283490067864270587903487054055771220891230457293541483349318454292185535105843223832635505088290299189694708642803512985695237955482742076630175319932666466727247533534273883574106082812596112619451584368301932307526346959472906393434974680528706108436779038380899665877217109319173882898553333418446092349055896688461157553949930538820227030755069352153649795288256976614169679220058043260733423153332066479257730886973272918446274696537697469049839833794778205207416895664089052952078797287976504193172549637158287303499937788200983924105154095634362974569517931891725425719916000411660230261923632519853628202235979616998960963221928153178295261414724338615968808559724227382755121465090161648677333614396092396673432482032153833806791882707934304937221303090546107597009070932457425824285012787714510769307474779059391139952425633258132782596198911655183941344611256931502155016794913429111322056875228635147890596135817344316513561550033444866587533227814422825749880746403294416633367223530070185115338541481129975048223133164602492144933920099606032252085761112938834330011022649011376778996302252734016005796524074594658215496249110601727375726656371773623664348577323110080389394526219874761429744545375158117423400605914827962414074747804286682796435675337482894236990982632134464442025284339756926487056620265887565304903235892067715822518580966474837622734991507891406416841248415621411524050162358229431190544737633030248723024919509731053575082917037690444905035869235111144147965023585039160520022380598036534041306287860528979308417364426686726873641933879183425076513082936534015900113511284466522103934571898350850903098501711255447687907733759779740603278716954257454061199180008989051784339308268040226545649)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [51629088788521821898225098276971374365378469112337116710062594,6302379002505105212183686774639262668612282184717329779257,6302379012005311880643513157364048275363134694206024370749,13381035170253353761456693683714755907792587327,3109815400085126236027799718464,422945496753350383238205642803117480545828229508675177421158140482,232516745797900955219415170353431002884127533162727195176346958105852070775369,51629138010985356448959726995042649312639262132662733452003914,51629088896279068458768551554400285015030672593536615831226955,25962128096456232452716142611319373,422945495870519199006418681018681477364016978713140385170498439762,15603934672380189156104971965241181232797737039224058088525655061356836920587008789078,276876482798848541182446196,2416734624242149627904492620414,6302379014562939745972593264685969441533182508687959181951,3070196483124643542324197968514,310731423892980938812476051,6302379002505105212183683529453726084345014361956169992852,6302385011104157714667266654404838076442412156979183012501,6302379023331949569958010773908078437830880626623554439830,28383391816098126022488154590328787498139877796299463573875782518687320728,6302379023331949569958010773908078437830880626623554439836,6302385011104157714667266898229508214090911101110690171555,575683576952569623251140959904380599602579190238340291373365931984135881671771079956693057058224616917671,6302382017948804460978090173396949957894750492418036910868,5709578821958819400768405859999900212760005397,422945495944141844884243068001960923496477949964200737918000483098,232516745029465129861925518886496632752366463074160876376363683935557436132142,6302379002505105212185016327153601242911912774933899299818,422945495355570764990260005058367535093337326808362612393666989036,232516745029465129861999165479079186137939863184340732849209546880034158726143]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 590547248561384746434018334138542489986641085194762460810465323698586181907132199636229072362366380885566873904024297285788916900644234129161634657052910012642216709613282003847080548028613786070054213998443633305742812817228757337778164842182065059381993285274756386265996309785664887359349184102905900522437738363518297594002420660659632508531730496149093345825051384637441300588102334140892713906949363022098724507188732850269501172916960268251986689211058412101415638165296357074390320299146873004620713096228252415982199478147644173830712729163096191380564995921384163773747942161821474880122586477877295003458896331819007639794853036925206719414268775442969371538366407633354201301566133759453399150657392032353097823230852990934549211779177705120202623294798718404411636891482633992982487311829527366693982011472643919348103030009262899094941558419912316209440918373681387862352932011476831713179309512103293952559638374262197255964077991851965681306899278322209354947471728712227381174765540587274787458306429993662031739434904246890789144717733369724144706723583092514923181030616460298195690438976031659503418627699191686124954979435333166013947944236121369334867520329628038885599646474937850579930197464413962998952219527993461142745595845802715720382933977296794735011670273130751090977058856486013086755861503525111427132826912535895617067708489078104502692181433640709024739532067138285759566169916755158806420703453309257250149785122965402691681949130424009223531932178056060320027820245616696451739866718247920102640457921404852131081481025341667508406942288520333525920020313841951892739613480657558116555399939631412853030698605881924072805806995293085770852181725138843817663427114728924014564181131567051615731069795020197797982872941316496262055659418922814949841924057050627271482643192092938336183002798964756730641153520112760037812574339404913315161713494458686988249064301834906540453470717779987447392834221410139979200077669674851859940890912129997985879048384924740128667590799989294181941475529670219348371588935979343320077543781487428863548847782412676878152341340244303900642536030900473937065054785569751541391099673160117305997229500065319133444621294442237251557660567693680487882877219122241382362160317103439623464893746067148959885496436104796975523869677579430441181773763198416388064096882029598749037936700098642139543224241961364512601368892171191549820470209044900490793708771876954140532872187960335580768303441902647870243683690285518126223708932559886683854880867926756496088204804828020339206672805259654969458929641448769334557777062455019848469200983324430710697973997719935859426591228679649022313409470802321284438014463326655582388190599100828736009530898699276788160187198708616874451781568989384951291410516422402202854167078222459783939868785691185390655179608246874206372582184681139590769194125091132579728159691401349572162574815941164853299756304063064624410528239281093095111377543777572389414626075669711552187725833223140424135179705722809)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [769333374329236476096640590368810380852858377076657350,769333374329236476096641144973202125952777052643839178,769333374329236476096640590368810380852867175854034313,28383391781538914413793353286507189940571745930363135714445889489685368233,10280484773694002045871931697870099183566778644668457366720457918499948834652537220111769598348739,10480843559248955486109756731603808917590094282039739757260511565063898005387303674840985687444933,51629088956152041105920127638731768644936054495713054096805365,249132661857096399188331503990713613467529774907141455653674240406398493488577681111994770579173592953798820651124843206603787775]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 847064032561037120404463116919688884597747813092256795997539875031877988852434574527680437413646796899034947654520126891634696035759578965433251256532308807624450298748760376515057398531194083503767385541038515609657667722862542377786482434120990168024978873627780229865091759952097796710690091169661883281200372903715861173928192386349290676165345667585492354364183641474119963282034724328394293452898588187779046631365591554072578791407620712142249142328513008451878306007428955802667379984479416299998722846782187649188052415301961887092962513614574133624119390027885999378995665971843754878710429565358908165131264541559884814538608022225661894737158128102455709489627095322679494655856126515611262572467769936201931125305411159188319337488088745957115232590736071611544407814861130302155559984618141245259066328550597994966038962613642551936177587750449285094550288752858157573897865033323673234113617564626307260014794166688224321669707295975361412019933908928176906898728711186391882251665686541241221268452687280807507063336530944100233041273634487506486868699608759971218626565055167930709148905888738370019058642375756691365940600310094777632969282403455229851723949250477262364255805105720523942845190206884165796764285319387155572947367954781911872317400381308320815176608278250617583080036186031518684895211243073458392890391707302007768152634484943325148951868394966128726280535013005009658388587164438503546533176377981766162484440115452113278003624746321986602091916607713335492274056484146399123994254684549366898825088418560555548557820810797658281050099907457577953850927203888706693740119733458168093052943553703786670472833497523650675884485245086102374698493294487818804430907575563028163372932174701266991900516777330967606737681267365297318565039820621809762303845519133924296654596306221833885356308165070472722578145090894859170193966912216029923886397280692509818944209449360570202710099125641399906554836709234068741192719617774491222360204086644309772598900378181555649766268583514345263275307955351039123947057576107807789404643497757310233985260369391126099833789235808008166040150437141880745015128556989512398680918684385771832822546306873937170979487576231716576876985313128947030575815266403492020323299917664556511373981770212208041557393695988297658807379518411605049487230924515879134090452266880173529970460764767590456206062189748407533477572981749208074166585613337643041808991724141327045589197338063751451946985403785148427665238460138728778885707334819529691637341549408300479944876584953342047613111760010152119534084024528497461901396140663726996293618478063843811323849311406941669571625068740959112277234881148173246674976346474372132251722061813260272639008408131861120847024110470393555517411949208605145695592)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [93912765421049374523515697066505173443952438595311]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 240 s31 19968 (Replay.Compact.unpack 240 19968 18630039114393890159693841337604660306165156086054555605894058719474408007808510157717457432986114737937820332260212108257126437621142359167352487810089830630043519763847207074621680230043517028237360529617640590170520467039679419673120631775507942268387246058803861790853784259097361848149912524524276487858543168706135952556395673616459704763013576694351880972544739335421799358506372195962658589130671028309386427997511377941856814548611786877850405966419706017347329061216779931952158860993005408657529631215776738048270889492807822343212701882406167924164900107883623845586379155170274797487117118040386422948279967228575712953819984089328448409905442638682869165586218748846036884366300603407156628763977904982303099159370547855343623813297498797807667871625360398380284065142433796149348414022980330756691517410192502951384834997158674097839554091233593465524776664058133623571521475804015597899373971819853634933341882898990307876980369157881299224314411389896781213020189261683575456800715574717175854562155670495820260718452771627006510515897679078429669007462235669269217044742466276907466263339047741004660294277101758470167137403897458365812310549211850835247044640906963649748838225824030081026801209598402232837397112103861270945841845010469163619889095154521884943324832600993076914654002977512)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 246058189629296915281373107356644158248659480005217346847950097831614893522944 := by
  have h := step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))) 20207
  rw [show get s32 20207 = 246058189629296915281373107356644158248659480005217346847950097831614893522944 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H4 := by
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
  have bit11 : assign z 126 = true := by
    have eq : assign z 126 = true ↔ Seen z 61 1 := cell (x:=61) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (246058189629296915281373107356644158248659480005217346847950097831614893522944 : Nat).testBit i → i=29 ∨ i=40 ∨ i=53 ∨ i=55 ∨ i=59 ∨ i=65 ∨ i=156 ∨ i=180 ∨ i=182 ∨ i=192 ∨ i=253 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (246058189629296915281373107356644158248659480005217346847950097831614893522944 : Nat) < 2^k := lt_of_lt_of_le (show (246058189629296915281373107356644158248659480005217346847950097831614893522944 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (246058189629296915281373107356644158248659480005217346847950097831614893522944 : Nat).testBit i.val → i.val=29 ∨ i.val=40 ∨ i.val=53 ∨ i.val=55 ∨ i.val=59 ∨ i.val=65 ∨ i.val=156 ∨ i.val=180 ∨ i.val=182 ∨ i.val=192 ∨ i.val=253 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
