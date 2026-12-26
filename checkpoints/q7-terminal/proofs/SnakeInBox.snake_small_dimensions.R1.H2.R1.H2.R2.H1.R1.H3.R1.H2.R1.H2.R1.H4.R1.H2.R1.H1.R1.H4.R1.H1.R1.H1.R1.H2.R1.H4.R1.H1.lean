import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 10939949187))))) (.fork (.fork (.fork (.fork (leaf 58638879653990817760051331) (leaf 37934023614467)) (.fork (leaf 77524764762243) (leaf 81922811273347))) (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (.fork (leaf 7231862348606289805445) (leaf 39033266823171)) (.fork (leaf 39033669476355) (leaf 39034206347267))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 39035280089091) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (leaf 22541666164741)))) (.fork (.fork (.fork (leaf 22541666230281) (leaf 84122371432581)) (.fork (leaf 110510650499205) (leaf 92919001325701))) (.fork (.fork (leaf 110511187370117) (leaf 92919001391241)) (.fork (leaf 110511187435657) (leaf 110512261177481))))) (.fork (.fork (.fork (.fork (leaf 110512261243017) (leaf 7379454317793297612932)) (.fork (leaf 1138699) (leaf 41232558546947))) (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 41234571812867) (leaf 111609893707907)))) (.fork (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (leaf 1155085))) (.fork (.fork (leaf 24740957921293) (leaf 24740957888517)) (.fork (leaf 42334217805837) (leaf 95117487743109))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 7526974222789667537028))) (.fork (.fork (leaf 7527046286980775231620) (leaf 25840603766799)) (.fork (leaf 96217938927759) (leaf 7600770206283894702214)))) (.fork (.fork (.fork (leaf 7600842271574514024582) (leaf 1187857)) (.fork (leaf 97316511015049) (leaf 114908697059465))) (.fork (.fork (leaf 114909770817679) (leaf 6493974569610265067656)) (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016))))) (.fork (.fork (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (leaf 1204243))) (.fork (.fork (leaf 12645793161219) (leaf 83023128322179)) (.fork (leaf 85222151577731) (leaf 116008477155459)))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 116008611373187)) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 46731190509587) (leaf 46731190542357))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 46731190509573) (leaf 99516071190675)) (.fork (leaf 117108257235091) (leaf 117110136283283))) (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (leaf 117110136283269)))) (.fork (.fork (.fork (leaf 7822122132367603810436) (leaf 7822230220957683957892)) (.fork (leaf 1237015) (leaf 87421443301523))) (.fork (.fork (leaf 100615582834835) (leaf 100615985504407)) (.fork (leaf 118209782161559) (leaf 100615985488019))))) (.fork (.fork (.fork (.fork (leaf 118209782145171) (leaf 118209782210711)) (.fork (leaf 7895918115861830975622) (leaf 1253401))) (.fork (.fork (leaf 48929945329673) (leaf 84626873552489231146975240)) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)))) (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 101715094462613)) (.fork (leaf 101715631349911) (leaf 119307817394327))) (.fork (.fork (leaf 101715094462601) (leaf 119309428007063)) (.fork (leaf 101715094446217) (leaf 119309428072601))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 6789122479188201341064) (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596))) (.fork (.fork (leaf 7969822186296669536392) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (leaf 17044376608787)))) (.fork (.fork (.fork (leaf 50029859676187) (leaf 102815008776339)) (.fork (leaf 120407194820755) (leaf 120409073901723))) (.fork (.fork (leaf 120409073868947) (leaf 6862900449933387776138)) (.fork (leaf 8043492070650799079562) (leaf 8043618171440365453450))))) (.fork (.fork (.fork (.fork (leaf 8043618172539877081226) (leaf 85835946946058649289785356)) (.fork (leaf 85837127537679366701088780) (leaf 85837127663781805736280084))) (.fork (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668)) (.fork (leaf 85837127663781805736230924) (leaf 1302559)))) (.fork (.fork (.fork (leaf 52231030431767) (leaf 86440483642843358226989070)) (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582))) (.fork (.fork (leaf 88521357615255) (leaf 105014166282395)) (.fork (leaf 122606352326811) (leaf 122606352326807))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 87421577519247) (leaf 122606218076311)) (.fork (leaf 105014032031887) (leaf 122606218076303))) (.fork (.fork (leaf 105014031999119) (leaf 122606218043535)) (.fork (leaf 122608365592727) (leaf 8191210140627843104910)))) (.fork (.fork (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)) (.fork (leaf 1318945) (leaf 35736342749213))) (.fork (.fork (leaf 53328528793629) (leaf 18144022437905)) (.fork (leaf 35736342749209) (leaf 35736342749201))))) (.fork (.fork (.fork (.fork (leaf 53330676293663) (leaf 18143888220177)) (.fork (leaf 35736342732825) (leaf 53328528777241))) (.fork (.fork (leaf 35736342732817) (leaf 53328528777233)) (.fork (leaf 53330676293661) (leaf 35736342700049)))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 8265006124671624773784) (leaf 8265006124671624773776))) (.fork (.fork (leaf 1335331) (leaf 91820295217283)) (.fork (leaf 94019318472835) (leaf 124805644050563))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 94019452690563) (.fork (leaf 98417499201667) (leaf 124805778268291))) (.fork (.fork (leaf 124806046703747) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (leaf 24741763391523)))) (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 95119098552483) (leaf 99517145063587))) (.fork (.fork (leaf 125905424130211) (leaf 99517413499043)) (.fork (leaf 125905692565667) (leaf 125906229436579))))) (.fork (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (leaf 99517145063557))) (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 99517413499013) (leaf 125906229502117)))) (.fork (.fork (.fork (leaf 125905692565637) (leaf 125906229436549)) (.fork (leaf 6641602578041397330052) (leaf 8412526040113757855906))) (.fork (.fork (leaf 8412490009117514285188) (leaf 8412526040113757855876)) (.fork (leaf 1368103) (leaf 56627600613411))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 96218610196643) (leaf 100616656707747)) (.fork (leaf 100617059377319) (leaf 127005338443943))) (.fork (.fork (leaf 127005875314855) (leaf 100617059360931)) (.fork (leaf 127005875298467) (leaf 127005875364007)))) (.fork (.fork (.fork (leaf 8486285992611741450374) (leaf 1384489)) (.fork (leaf 57727649128457) (leaf 89462576903014139050622984))) (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347826477860678565896)) (.fork (leaf 101716168335525) (leaf 92919941079177))))) (.fork (.fork (.fork (.fork (leaf 101716705222823) (leaf 101716168335497)) (.fork (leaf 128105521160359) (leaf 8560118009301034123428))) (.fork (.fork (leaf 8560081976655523119240) (leaf 8560118009301034123400)) (.fork (leaf 8560118009301034107016) (leaf 1400875)))) (.fork (.fork (.fork (leaf 58826892337187) (leaf 96218878664867)) (.fork (leaf 102816082665643) (leaf 129204361732267))) (.fork (.fork (leaf 102815948431523) (leaf 129205167038635)) (.fork (leaf 102816082649251) (leaf 129204361715875))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 129205167055019) (.fork (leaf 129205167022243) (leaf 6862972516324592599178))) (.fork (.fork (leaf 8633859947400709554314) (leaf 8633913990596238000266)) (.fork (leaf 8633913991695749628042) (leaf 1417261)))) (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 103915728511147)) (.fork (leaf 103915460059301) (leaf 130303739125925))))) (.fork (.fork (.fork (.fork (leaf 103915460059277) (leaf 130304812884139)) (.fork (leaf 103915728511141) (leaf 130304007577765))) (.fork (.fork (leaf 103915460010125) (leaf 6936768500368374268044)) (.fork (leaf 8707709976289488486564) (leaf 8707655931444491223180)))) (.fork (.fork (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132)) (.fork (leaf 8707709976289488437388) (leaf 1433647))) (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (leaf 97318524510375))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131403519221927) (leaf 131403384971431)) (.fork (leaf 105015105872015) (leaf 131404458746023))) (.fork (.fork (leaf 8781505959783715651750) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (leaf 1450033)))) (.fork (.fork (.fork (leaf 35737416622125) (leaf 35737416622121)) (.fork (leaf 35737416622097) (leaf 35737416605737))) (.fork (.fork (leaf 26941055115281) (leaf 35737416605713)) (.fork (leaf 35737416572945) (leaf 132503030849709))))) (.fork (.fork (.fork (.fork (leaf 132503030849705) (leaf 132503030849681)) (.fork (leaf 97318390276241) (leaf 132503030833321))) (.fork (.fork (leaf 132503030833297) (leaf 132503030800529)) (.fork (leaf 8855301943827497320616) (leaf 8855301943827497287824)))) (.fork (.fork (.fork (leaf 133602945179827) (leaf 133603213615283)) (.fork (leaf 133602810945699) (leaf 133602810945683))) (.fork (.fork (leaf 133603213631667) (leaf 133602945163427)) (.fork (leaf 133602945163411) (leaf 133603213598883))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133603213598867) (.fork (leaf 103916265447589) (leaf 103916265447573))) (.fork (.fork (leaf 101716973625493) (leaf 103915996881045)) (.fork (leaf 134702859460773) (leaf 6936804533563976614036)))) (.fork (.fork (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)) (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012))) (.fork (.fork (leaf 9002857885867424645268) (leaf 101717107859607)) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158))))) (.fork (.fork (.fork (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630))) (.fork (.fork (leaf 1515577) (leaf 35737953443865)) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (.fork (leaf 66524279021593) (leaf 101717107974313)) (.fork (leaf 101717107974297) (leaf 136901614297269))) (.fork (.fork (leaf 101717107875993) (leaf 136901614297257)) (.fork (leaf 136901614297241) (leaf 101716973658265))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136901614280873) (leaf 136901614280857)) (.fork (leaf 9150449853405299277976) (leaf 103916399583387))) (.fork (.fork (leaf 105015911211163) (leaf 102816351084699)) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)))) (.fork (.fork (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)) (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882))) (.fork (.fork (leaf 1548349) (leaf 35738221912093)) (.fork (leaf 68723839311917) (leaf 68723839311901))))) (.fork (.fork (.fork (.fork (leaf 68723570745373) (leaf 103916399665325)) (.fork (leaf 139100906021045) (leaf 139100906021037))) (.fork (.fork (leaf 139100905971885) (leaf 9298023808194401632412)) (.fork (leaf 9298023808193998979228) (leaf 1564735)))) (.fork (.fork (.fork (leaf 35738356146207) (leaf 105015911309487)) (.fork (leaf 105015911309471) (leaf 140200551866551))) (.fork (.fork (leaf 105015911243935) (leaf 140200551866543)) (.fork (leaf 140200551866527) (leaf 105015642808479))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140200551833775) (.fork (leaf 140200551833759) (leaf 140200551768223))) (.fork (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)) (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)))) (.fork (.fork (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)) (.fork (leaf 1613893) (leaf 55531042021381))) (.fork (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380)) (.fork (leaf 117111747322053) (leaf 125907840344261))))) (.fork (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (leaf 125908377247941))) (.fork (.fork (leaf 117111747289221) (leaf 125907840311429)) (.fork (leaf 125908377182341) (leaf 7822338331541218279556)))) (.fork (.fork (.fork (leaf 8412634141899923931268) (leaf 8412670172895966150788)) (.fork (leaf 70) (leaf 198))) (.fork (.fork (leaf 4899528711) (leaf 5839052807)) (.fork (leaf 6912794631) (leaf 807167736395659413314345648134))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 14430052551) (leaf 15503794375)) (.fork (leaf 13490512007) (leaf 15503909063))) (.fork (.fork (leaf 14430036103) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (leaf 1646665)))) (.fork (.fork (.fork (leaf 44535120453701) (leaf 48933166964805)) (.fork (leaf 57729259987013) (leaf 57730333745223))) (.fork (.fork (leaf 57729259986953) (leaf 114912455614661)) (.fork (leaf 128106595147973) (leaf 110514274869385))))) (.fork (.fork (.fork (.fork (leaf 119311039013063) (leaf 114912455614601)) (.fork (leaf 128107668906183) (leaf 119310502125705))) (.fork (.fork (leaf 128106595147913) (leaf 8560262142083443753096)) (.fork (leaf 74) (leaf 202)))) (.fork (.fork (.fork (leaf 817072465783336024931681452042) (leaf 14698520779)) (.fork (leaf 15772262603) (leaf 13758980235))) (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1679437) (.fork (leaf 44535388921925) (leaf 51132458688525))) (.fork (.fork (leaf 114912724082885) (leaf 121510062301387)) (.fork (leaf 114912724082829) (leaf 121509793849541)))) (.fork (.fork (.fork (leaf 130305886871749) (leaf 112713566560397)) (.fork (leaf 130306960629963) (leaf 121509793849485))) (.fork (.fork (leaf 130305886871693) (leaf 8707854109071898083468)) (.fork (leaf 44535523139655) (leaf 52232104534087))))) (.fork (.fork (.fork (.fork (leaf 43435743043599) (leaf 122609439695047)) (.fork (leaf 131405532717255) (leaf 1712209))) (.fork (.fork (leaf 101553901283135817486237712) (leaf 132505178579145)) (.fork (leaf 132505178579089) (leaf 132505178546321)))) (.fork (.fork (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360)) (.fork (leaf 1728595) (leaf 133605092925651))) (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605361377491) (leaf 133605092909203))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133605361344659) (leaf 8043744303020015894674)) (.fork (leaf 1744981) (leaf 102762974726248130400632900))) (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)))) (.fork (.fork (.fork (leaf 102762974726248130400518164) (leaf 121510599237843)) (.fork (leaf 119311307530437) (leaf 119311307530389))) (.fork (.fork (leaf 121510330785989) (leaf 121510330785941)) (.fork (leaf 121510599237829) (leaf 121510330671253))))) (.fork (.fork (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108))) (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 122610110881991) (leaf 119311441649815)))) (.fork (.fork (.fork (leaf 122609976631495) (leaf 118211661586583)) (.fork (leaf 122609976533143) (leaf 135804116066455))) (.fork (.fork (leaf 9076798002144061571222) (leaf 1777753)) (.fork (leaf 53332287348821) (leaf 66526426882133))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66526963769431) (.fork (leaf 66526426882073) (leaf 53332287332425))) (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865737) (leaf 66526426865689)))) (.fork (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (leaf 66526426767385))) (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136903762043033) (leaf 136903762026697))))) (.fork (.fork (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136903761928345) (leaf 9150593986187843240136))) (.fork (.fork (leaf 8265118743802991411352) (leaf 9150593986187843240088)) (.fork (leaf 9150593986187843141784) (leaf 9150593986187708924056)))) (.fork (.fork (.fork (leaf 1794139) (leaf 122610379350219)) (.fork (leaf 121510733439179) (leaf 121510733373595))) (.fork (.fork (leaf 122610245066955) (leaf 122610245001371)) (.fork (leaf 120410684874907) (leaf 138003407790235))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 68725987057755) (leaf 68725718605853))) (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 68725987057741) (leaf 68725987057693)))) (.fork (.fork (.fork (leaf 68725718556749) (leaf 51132995575837)) (.fork (leaf 68725718556701) (leaf 68725718491165))) (.fork (.fork (leaf 139103053766869) (leaf 139103053717709)) (.fork (leaf 8265136760400524181660) (leaf 9298167940976811344028))))) (.fork (.fork (.fork (.fork (leaf 9298167940976811278492) (leaf 9298167940976408625308)) (.fork (leaf 1826911) (leaf 53332690034719))) (.fork (.fork (leaf 53332690001951) (leaf 140202699612375)) (.fork (leaf 140202699612319) (leaf 140202699579551)))) (.fork (.fork (.fork (leaf 8265145767599913156766) (leaf 53332690051161)) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184))) (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (leaf 63228831637603))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 63229100073059) (.fork (leaf 63228697403427) (leaf 133606166798563))) (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 133606435217571) (leaf 8634112179769926238370)))) (.fork (.fork (.fork (leaf 1876069) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (leaf 107598678076771388835266596))) (.fork (.fork (leaf 107598678076773038304034852) (leaf 128108474425509)) (.fork (leaf 130307497681093) (leaf 130307497681061))))) (.fork (.fork (.fork (.fork (leaf 125909316706469) (leaf 134705812644005)) (.fork (leaf 128108474179749) (leaf 134706081079493))) (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)))) (.fork (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 128108608413863) (leaf 131407143526599))) (.fork (.fork (leaf 127008828350631) (leaf 135805726941383)) (.fork (leaf 131407143297191) (leaf 135805189808295))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 66527500755045) (leaf 66527500754985))) (.fork (.fork (leaf 66527500738601) (leaf 66527500509225)) (.fork (leaf 132506789404901) (leaf 136904835916005)))) (.fork (.fork (.fork (leaf 136905372803303) (leaf 132506789404841)) (.fork (leaf 136904835915945) (leaf 136905372803301))) (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899593) (leaf 136905372803273))))) (.fork (.fork (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 8855486620552901755048) (leaf 9150634525732254580904))) (.fork (.fork (leaf 9150666052579047833768) (leaf 131407546245323)) (.fork (leaf 130307900334283) (leaf 130307900137643)))) (.fork (.fork (.fork (leaf 131407411962059) (leaf 131407411765419)) (.fork (leaf 129207851638955) (leaf 9224444023324234498218))) (.fork (.fork (leaf 1941613) (leaf 68726792478821)) (.fork (leaf 59930565189677) (leaf 68726792478765))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68726792429645) (.fork (leaf 68726792429613) (leaf 59930162339885))) (.fork (.fork (leaf 68726792233005) (leaf 132507057873125)) (.fork (leaf 132507057873069) (leaf 139104127639781)))) (.fork (.fork (.fork (leaf 139104127639725) (leaf 139104396091621)) (.fork (leaf 132507057823949) (leaf 132507057823917))) (.fork (.fork (leaf 139104396091597) (leaf 139104396091565)) (.fork (leaf 132507057627309) (leaf 139104127590605))))) (.fork (.fork (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (leaf 9298240007368016167116))) (.fork (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476)) (.fork (leaf 9298226494919463764140) (leaf 1957999)))) (.fork (.fork (.fork (leaf 140203907735787) (leaf 132507192090799)) (.fork (leaf 140203907735783) (leaf 132507192058031))) (.fork (.fork (leaf 140203907735727) (leaf 140203773485231)) (.fork (leaf 140203773452463) (leaf 8855513644349823500462))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141303419363565) (leaf 141303419363561)) (.fork (leaf 141303419363537) (leaf 141303419363505))) (.fork (.fork (leaf 141303419347153) (leaf 141303419314353)) (.fork (leaf 8892402629997261095088) (leaf 114)))) (.fork (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 7852679267))) (.fork (.fork (leaf 7852679251) (leaf 8255365235)) (.fork (leaf 7986896995) (leaf 7986896979))))) (.fork (.fork (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 7718330451) (leaf 16577896691))) (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (leaf 16443662515)))) (.fork (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (leaf 16577880243))) (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (leaf 16309313747))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16309182643) (.fork (leaf 75566940623010503428030642) (leaf 2007157))) (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (leaf 68727329415269)))) (.fork (.fork (.fork (leaf 68727329415253) (leaf 64329148571733)) (.fork (leaf 136905641320677) (leaf 136905641320661))) (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 139104664576181))))) (.fork (.fork (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 9298276040562678857908))) (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 140204444672243) (leaf 136905775538407)))) (.fork (.fork (.fork (leaf 136905775538391) (leaf 136905775538359)) (.fork (leaf 140204310421735) (leaf 140204310421719))) (.fork (.fork (leaf 140204310421687) (leaf 135805995376823)) (.fork (leaf 135805995245751) (leaf 2039929))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))) (.fork (.fork (leaf 113643749955257345633878072) (leaf 141303956300009)) (.fork (leaf 141303956185305) (leaf 141303956185273)))) (.fork (.fork (.fork (leaf 136904835801273) (leaf 9187586568371679461560)) (.fork (leaf 2056315) (leaf 68727732068459))) (.fork (.fork (leaf 68727732068443) (leaf 140204713140467)) (.fork (leaf 139105067229419) (leaf 139105067229403))))) (.fork (.fork (.fork (.fork (leaf 139105067229371) (leaf 140204578857195)) (.fork (leaf 140204578857179) (leaf 140204578857147))) (.fork (.fork (leaf 138005018665147) (leaf 138005018534075)) (.fork (leaf 9372081034554964132026) (leaf 2072701)))) (.fork (.fork (.fork (leaf 68727732019293) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304224768221)) (.fork (leaf 141304224768189) (leaf 141304224653533))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141304224653501) (.fork (leaf 141304224522429) (leaf 139104127525053))) (.fork (.fork (leaf 9335178535360133824700) (leaf 141304358985967)) (.fork (leaf 141304358985951) (leaf 141304358953199)))) (.fork (.fork (.fork (leaf 141304358887647) (leaf 141304358887615)) (.fork (leaf 9408965512754617893054) (leaf 2105473))) (.fork (.fork (leaf 70926889590881) (leaf 70926889590849)) (.fork (leaf 70926889394241) (leaf 70926620958785))))) (.fork (.fork (.fork (.fork (leaf 141304359002361) (leaf 141304359002353)) (.fork (leaf 141304358969585) (leaf 141304224751857))) (.fork (.fork (leaf 9482770506747171700960) (leaf 9482770506747171569856)) (.fork (leaf 9482770506746634698944) (leaf 9482770504547611443392)))) (.fork (.fork (.fork (leaf 9482761497348356702400) (leaf 3195139)) (.fork (leaf 3219847) (leaf 3227907))) (.fork (.fork (leaf 3252619) (leaf 3326211)) (.fork (leaf 3350935) (leaf 3416479))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3514795) (leaf 3547567))) (.fork (.fork (leaf 3408153) (leaf 3424537)) (.fork (leaf 3473689) (leaf 3490073)))) (.fork (.fork (.fork (leaf 3375389) (leaf 3391773)) (.fork (leaf 3440925) (leaf 3490077))) (.fork (.fork (leaf 3522845) (leaf 3359007)) (.fork (leaf 3522847) (leaf 3408169))))) (.fork (.fork (.fork (.fork (leaf 3424553) (leaf 3457321)) (.fork (leaf 3506473) (leaf 3391789))) (.fork (.fork (leaf 3457325) (leaf 3359023)) (.fork (leaf 3457327) (leaf 3522863)))) (.fork (.fork (.fork (leaf 3375425) (leaf 3408193)) (.fork (leaf 3440961) (leaf 3473729))) (.fork (.fork (leaf 3506497) (leaf 3522881)) (.fork (leaf 3547567) (leaf 3195205))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3227973) (.fork (leaf 3162439) (leaf 3211591))) (.fork (.fork (leaf 3227975) (leaf 3195211)) (.fork (leaf 3244363) (leaf 3342667)))) (.fork (.fork (.fork (leaf 3178833) (leaf 3211601)) (.fork (leaf 3244369) (leaf 3391829))) (.fork (.fork (leaf 3424597) (leaf 3408225)) (.fork (leaf 3440993) (leaf 3490145))))) (.fork (.fork (.fork (.fork (leaf 3514795) (leaf 3539297)) (.fork (leaf 3391845) (leaf 3424613))) (.fork (.fork (leaf 3457381) (leaf 3482023)) (.fork (leaf 3252619) (leaf 3408249)))) (.fork (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3473785) (leaf 3506553))) (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (leaf 3391869))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3416479) (leaf 3441021)) (.fork (leaf 3473789) (leaf 3506557))) (.fork (.fork (leaf 3539325) (leaf 3383707)) (.fork (leaf 67) (leaf 195)))) (.fork (.fork (.fork (leaf 1105931) (leaf 10200743943)) (.fork (leaf 10201653272) (leaf 10603446279))) (.fork (.fork (leaf 10604306462) (leaf 11543830572)) (.fork (leaf 11677319175) (leaf 11678048302))))) (.fork (.fork (.fork (.fork (leaf 12080021511) (leaf 12080701492)) (.fork (leaf 12482723847) (leaf 12483354682))) (.fork (.fork (leaf 14228185172) (leaf 15033171975)) (.fork (leaf 15033491552) (leaf 15301927012)))) (.fork (.fork (.fork (leaf 16107044871) (leaf 16107233392)) (.fork (leaf 16643981319) (leaf 16644104312))) (.fork (.fork (leaf 16912449543) (leaf 16912539772)) (.fork (leaf 17046683655) (leaf 17046757502))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9664815120) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (.fork (leaf 10603446283) (leaf 10604339230)) (.fork (leaf 11543085067) (leaf 11543863340)))) (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (leaf 12080734260))) (.fork (.fork (leaf 12482723851) (leaf 12483387450)) (.fork (leaf 14227767307) (leaf 14228217940))))) (.fork (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 15301640203) (leaf 15301959780))) (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16643981323) (leaf 16644137080)))) (.fork (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 17046683659) (leaf 17046790270))) (.fork (.fork (leaf 83572547584016) (leaf 86871082516496)) (.fork (leaf 94567664025616) (leaf 95667175669776))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 98965710602256) (leaf 102264245534736)) (.fork (leaf 123154966773776) (leaf 131951059927056))) (.fork (.fork (leaf 136349106503696) (leaf 138548129792016)) (.fork (leaf 139647641436176) (leaf 86871619387416)))) (.fork (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (leaf 102264782405656))) (.fork (.fork (leaf 10201194520) (leaf 116558433779736)) (.fork (leaf 123155503644696) (leaf 125354526933016))))) (.fork (.fork (.fork (.fork (leaf 131951596797976) (leaf 136349643374616)) (.fork (leaf 138548666662936) (leaf 139648178307096))) (.fork (.fork (leaf 94568603549726) (leaf 98966650126366)) (.fork (leaf 102265185058846) (leaf 10603847710)))) (.fork (.fork (.fork (leaf 116558836432926) (leaf 123155906297886)) (.fork (leaf 125354929586206) (leaf 131951999451166))) (.fork (.fork (leaf 136350046027806) (leaf 138549069316126)) (.fork (leaf 139648580960286) (leaf 95669054717996))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 98967589650476) (.fork (leaf 102266124582956) (leaf 116559775957036))) (.fork (.fork (leaf 123156845821996) (leaf 125355869110316)) (.fork (leaf 131952938975276) (leaf 136350985551916)))) (.fork (.fork (.fork (leaf 138550008840236) (leaf 139649520484396)) (.fork (leaf 98967723868206) (leaf 102266258800686))) (.fork (.fork (leaf 11677589550) (leaf 116559910174766)) (.fork (leaf 131953073193006) (leaf 136351119769646))))) (.fork (.fork (.fork (.fork (leaf 138550143057966) (leaf 139649654702126)) (.fork (leaf 102266661453876) (leaf 12080242740))) (.fork (.fork (leaf 116560312827956) (leaf 123157382692916)) (.fork (leaf 125356405981236) (leaf 131953475846196)))) (.fork (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 139650057355316) (leaf 12482895930))) (.fork (.fork (leaf 13893058618) (leaf 116560715481146)) (.fork (leaf 123157785346106) (leaf 125356808634426))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131953878499386) (leaf 136351925076026)) (.fork (leaf 138550948364346) (leaf 139650460008506))) (.fork (.fork (leaf 15033172047) (leaf 15301640271)) (.fork (leaf 16107044943) (leaf 16643981391)))) (.fork (.fork (.fork (leaf 16912449615) (leaf 17046683727)) (.fork (leaf 17047347326) (leaf 123159530176596))) (.fork (.fork (leaf 125358553464916) (leaf 131955623329876)) (.fork (leaf 136353669906516) (leaf 138552693194836))))) (.fork (.fork (.fork (.fork (leaf 139652204838996) (leaf 125359358771296)) (.fork (leaf 131956428636256) (leaf 136354475212896))) (.fork (.fork (leaf 138553498501216) (leaf 139653010145376)) (.fork (leaf 131956697071716) (leaf 136354743648356)))) (.fork (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 139654083887216) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩,⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 35] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩,⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩,⟨⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)),⟨(m.upC 5 1 [1, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩⟩,⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩,⟨(m.upC 7 1 [6, 3, 23] (by decide)),(m.upC 7 1 [6, 3, 39] (by decide))⟩⟩,⟨⟨(m.upC 7 1 [6, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩⟩,⟨⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩,⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩,⟨⟨(m.upC 11 0 [9, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 27] (by decide))⟩,⟨(m.upC 11 1 [10, 15, 27] (by decide)),(m.upC 11 1 [10, 15, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 3, 27] (by decide)),(m.upC 11 1 [10, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [9, 3, 27] (by decide)),(m.upC 11 1 [15, 27, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [13, 14, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))⟩,⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 0 [10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [15, 12, 10] (by decide)),(m.upC 14 1 [15, 12, 30] (by decide))⟩,⟨(m.upC 14 1 [15, 12, 46] (by decide)),(m.upC 14 1 [15, 10, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 14 1 [12, 10, 6] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 6, 30] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [10, 6, 30] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩,⟨(m.upC 14 1 [10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 31] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 7, 31] (by decide)),(m.upC 15 0 [13, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩,⟨(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide)),(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))⟩⟩,⟨⟨(m.sepC 16 (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 0, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),⟨(m.upC 16 1 [18, 24, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [19, 21, 1] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 21] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩,⟨(m.upC 19 0 [23, 3, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 19 1 [18, 23, 27] (by decide)),(m.upC 19 1 [18, 27, 3] (by decide))⟩,⟨(m.upC 19 1 [18, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 16, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 23, 29] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 21 1 [20, 29, 5] (by decide)),(m.upC 21 1 [20, 29, 53] (by decide))⟩,⟨(m.upC 21 1 [23, 17, 29] (by decide)),(m.upC 21 1 [23, 17, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩,⟨(m.upC 22 1 [18, 30, 6] (by decide)),(m.upC 22 1 [18, 30, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 19, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [21, 19, 31] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 19, 7] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [19, 31, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩,⟨(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide)),(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [26, 28, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)),⟨(m.upC 25 1 [27, 29, 17] (by decide)),(m.upC 25 1 [27, 29, 9] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.upC 25 1 [29, 17, 9] (by decide))⟩,⟨(m.upC 25 1 [29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.upC 26 1 [27, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [31, 19, 11] (by decide))⟩,⟨(m.upC 27 0 [31, 19, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [19, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 19] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩,⟨(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide)),(m.upC 28 1 [29, 20, 12] (by decide))⟩⟩,⟨⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.upC 28 1 [24, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.sepC 29 (by decide)),(m.upC 29 0 [31, 21, 13] (by decide))⟩,⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 0 [31, 13, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [28, 21, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [25, 21, 61] (by decide)),(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))⟩,⟨(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 30 1 [26, 22, 62] (by decide)),⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩,⟨(m.sepC 33 (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩,⟨⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩,⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩,⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.sepC 37 (by decide)),⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.sepC 39 (by decide))⟩⟩,⟨⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.sepC 40 (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.sepC 41 (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 43, 45] (by decide))⟩,⟨(m.upC 41 1 [40, 43, 33] (by decide)),(m.upC 41 1 [40, 43, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [40, 45, 33] (by decide)),(m.upC 41 1 [40, 45, 9] (by decide))⟩,⟨(m.upC 41 1 [43, 45, 33] (by decide)),(m.upC 41 1 [45, 33, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩⟩,⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 41, 47] (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 35] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 44 (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.upC 44 1 [36, 60, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [41, 37, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩,⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 48 0 [49, 52, 56] (by decide)),⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 51, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.upC 49 1 [48, 53, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 49 1 [48, 33, 17] (by decide)),(m.upC 49 1 [51, 57, 17] (by decide))⟩,⟨(m.upC 49 1 [51, 33, 17] (by decide)),(m.upC 49 1 [53, 57, 33] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [48, 34, 18] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)),⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 55 1 [54, 53, 63] (by decide)),(m.upC 55 1 [54, 51, 63] (by decide))⟩,⟨(m.upC 55 1 [54, 63, 39] (by decide)),(m.upC 55 1 [54, 63, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [53, 63, 39] (by decide)),(m.upC 55 1 [51, 63, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩,⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 56 1 [40, 24] (by decide)),⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [58, 63, 51] (by decide))⟩,⟨(m.upC 59 1 [63, 51, 43] (by decide)),(m.upC 59 1 [63, 51, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 59 1 [51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩,⟨(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 61 0 [60, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [60, 63, 45] (by decide))⟩,⟨(m.upC 61 1 [60, 63, 29] (by decide)),(m.upC 61 1 [63, 53, 45] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 61 1 [63, 53, 29] (by decide)),⟨(m.upC 61 1 [63, 45, 29] (by decide)),(m.upC 61 1 [53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.upC 62 1 [63, 60, 54] (by decide))⟩,⟨(m.upC 62 1 [63, 60, 46] (by decide)),(m.upC 62 1 [63, 58, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 62 1 [63, 54, 46] (by decide)),(m.upC 62 1 [63, 54, 30] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 1 [62, 61, 59] (by decide)),(m.upC 63 1 [62, 61, 55] (by decide))⟩,⟨(m.upC 63 1 [62, 59, 55] (by decide)),(m.upC 63 1 [61, 59, 55] (by decide))⟩⟩,⟨⟨(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)),(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide)),(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩,⟨(m.bitC 11 3 (by decide)),(m.bitC 11 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 13 0 (by decide)),(m.bitC 13 1 (by decide))⟩,⟨(m.bitC 13 2 (by decide)),(m.bitC 13 4 (by decide))⟩⟩,⟨⟨(m.bitC 13 5 (by decide)),(m.bitC 14 0 (by decide))⟩,⟨(m.bitC 14 5 (by decide)),(m.bitC 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩,⟨(m.bitC 19 4 (by decide)),(m.bitC 21 1 (by decide))⟩⟩,⟨⟨(m.bitC 21 3 (by decide)),(m.bitC 22 0 (by decide))⟩,⟨(m.bitC 22 3 (by decide)),(m.bitC 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩,⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩⟩,⟨⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 33 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 33 2 (by decide)),⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩,⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),(m.bitC 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 39 0 (by decide)),(m.bitC 39 1 (by decide))⟩,⟨(m.bitC 39 2 (by decide)),(m.bitC 41 1 (by decide))⟩⟩,⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 47 1 (by decide))⟩,⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 10 (by decide)),(m.bitC 47 5 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩,⟨⟨(m.bitC 49 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩,⟨⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩,⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩⟩,⟨⟨(m.bitC 61 5 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩,⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 25 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩,⟨(m.pairC 2 0 28 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩,⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩,⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩,⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 4 1 7 0 (by decide)),⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩,⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩,⟨(m.pairC 4 0 25 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 28 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩,⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩,⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩,⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩,⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 25 0 (by decide)),(m.pairC 7 0 28 0 (by decide))⟩,⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩,⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩,⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩,⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 25 0 (by decide))⟩,⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩,⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 21 0 25 0 (by decide)),⟨(m.pairC 21 0 28 0 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩,⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩,⟨(m.pairC 22 0 25 0 (by decide)),(m.pairC 22 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩,⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩,⟨(m.pairC 25 0 28 0 (by decide)),(m.pairC 25 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 47 0 (by decide))⟩,⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩,⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 28 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 38 1 (by decide)),(m.pairC 28 0 41 0 (by decide))⟩,⟨(m.pairC 28 0 47 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 28 0 55 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩,⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩,⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩,⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩,⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,151736094461965,310099059052558,327691245096975,362875617185808,433244361363473,327692318838802,362876690927635,433245435105300,362878838411285,433247582588950,433251877556247,50583172648986,332092513292315,340888606314524,464033908625437,340889143185438,464034445496351,393666775060512,464035519238177,367281180872738,376077273894947,499222576205860,376077810765861,393669996810278,499223113076775,499224186818600,19596021801,23354118186,27649085483,57720213549,62015180846,53959954479,62015639600,57718050865,62013018162,178140481753140,195732667797557,230917039886390,230921334984759,230917037920312,459649822396473,512426380529722,442056560644155,477244156055612,459649820430397,512430675628094,477242006474815,512426378563648,398961164933269543421546562,58794086467,63089053764,55033827397,63089512518,63086891079,34536232497912903700553,178141555494986,204529832726603,459650896138316,486040249208909,459650894303310,486039175204943,521223547293776,450852653797457,521227842523218,486039173369939,521223545458772,21745864790,25503961176,21206896730,32174977212080062009439,490440443531360,477245765029985,490439906529378,472846644777059,490439904563300,543216462696549,490441517404262,486042933760103,486042931925096,490440980271209,490440978436202,481642737930347,552013629591660,34536448719079703908461,512434432610414,525628574109807,508035312357488,543222907768945,525628572143730,543220758188147,525630184984692,521231601340533,521231599505526,525629647851639,525629646016632,516831405510777,31947657338,33021399163,31410196604,31409672317,33021464702,31946543232,33020809345,33020285058,66311590020,67385331845,65774129286,65773604999,67385397385,66311000202,66310475915,67384742029,67384217742,67383169167,60941766800,56645750929,302267762492004626020765842,274910391472275,266113224183956,266113223659669,274909317206166,274909316681879,257312835670168,547622564827289,547622564303002,547622563254427,556418657849500,556418657325213,556418656276638,538822176313503,538822175264928,538817880297633,266113761120418,266113760596131,560817778692260,547623101763749,547623101239462,547623100190887,560817240772777,560817239724202,543220758712491,543216463745196,274910928015533,274910927491246,560818852565167,556420268658864,556420268134577,556420267086002,560818315169971,560818314645684,560818313597109,552017925607606,552013630640311,30507002302834934255472677865918650,25962752060549764190503218990452924,3723878398533908715133967536318,290175845748689986590642367,295012731564574974149791937,2525699939344351588941450088643,27451673835331179581638,295005647204103767823323337,23909610725211147210956,2416152782,4026765520,6174249169,10469216466,36780085460,38390698198,40538181848,44833149146,3490025692,4026896606,7248122080,11543089378,37853958372,38390829286,41612054760,45907022058,402469848453355,411265941475564,398071264547053,398071264022766,411266478346479,402469311058160,402469310533873,411265404080370,411265403556083,391704363136410020340699380,391706724319651455163306229,31289353326164871090422,33650536567599693697271,33650680691583862575352,394124871286943072905269497,33945864629959086248186,472847183614203,481643276636412,468448598135037,481643813507326,472846644646143,481642737668352,226526510551297,235322603573506,222127925072131,508035851194628,516831944216837,503637265715462,516831405248775,25962752060549764190503219527389449,2525699939344351588937154498826,2357267556681259372349974155531,37635807919851809476878,305892768649057683332469008,257527913381994995692802322,2079965361398734984301899256084,1399406601705811616492400286812954677154074,114094936347,473913975381508598435877148,2476177510334555939557612818717,494455678061052546466844959,3723878398829110705291095970081,2476177510334592010144664064290,116243075363,301056917940763964056211749,291385511383846930658562343,36750364204313750999337,278084965896596592349352235,33650536567599694778668,31288614639056880046382,3268312835528038054057002471728,291386101679666085457367346,102286266675,113023684916,2436495720376259463441191375157,297423793991242605182685494,308311653576219430940381496,28042366043830084112698,229723062631056051436032315,102284431676,696981374102783336584288512231770890441022,478750269027835068952154431,102285480257,696981374102783342633197795423551758405955,3819501137640591685,101211738439,696981373615926277934134157719443315626312,308304126367774272855937355,2525627403204806843238224007500,162185370026511246986551563982979010893,113022505294,27747218134252147839312,1938474340153056681989179226570437772317014,67797605706495997883648211980384342362,105505788251,3763492480381354750471275680092,111948763487,301056475002715806500065634,37192671763905632932196,111950074213,284130628156466261864092008,3525797111177821447951515521385,37634727005355653271914,114095001963,284125610047548079492993389,295012731672674566863458670,101211345263,3179184781543543384335481311602,2466266734841771506305476989302,165507466301828424719526007485348647287,302259054529800367040696696,297430878405763610013012345,2436495720376259463441191571834,2466273982050450724810612576635,36749283289814641971582,302259202175839138057359744,308303240906033336071000449,37634654943360616010115,1822452069906183584195434549636,114094805381,295011697718145550341771654,696981374102783336584288512231770889916808,302266581756288516842918281,304684728327017044555895179,307104350853677382780359053,37193104116044647141778,3733781915305984538622387294611,33650104160455031427477,2357267558304590876233798455702,308312391481982579375968663,301058836456188620449812889,70456386216624323759461067773664432545,3729382946543309219,111946928548,86177124773,115170382246,297423351269384840449135017,3367340786149004507199608328618,2436528362258832773967503987116,297423793991242607867564462,101210689967,479958604479581744309408177,400169500385016218778800562,70457359891139638563532955323616924085,110873776566,115168022967,3733781910583005487027845075384,308312981777792938081489337,302259497341767518455140794,24502240263406274219370601326875067,4248764971648702732978275488188,2416735828444972180940004954558,295005647204108173386584511,115168154048,37635771961429442105794,253228318989209752806616308309103350217,5575845155423065240348478011911237322539143635,2436488466673677722497690833364,195868859424670205243167189,227305210955793596409876950,303466651661380148934578647,101209379288,276871759909884336914338266,2436495720376259463440117633499,3723878398533908723922275439069,3723878398533908688737902825952,28558900489821458297999871284515297,28558900523671824005096054492926434,1862074615562820714623477649891,22717170333583424735482398665904612,2436495720376259463445486866917,3367345621852282965716307153382,36749283285420354081260,3763492480381408725488492253677,31289353326164871647726,25962752089563983969367094224261616,2069166696128345225447508863902661367042546,213351479155282403686396023352931914232,111947452921,162184964378319173067663356096038965754,113021063675,86177518076,36749337333016075899391]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 30707875387499561945871585607909910502444898046134300515258746919855831801012546946806642591338551259291274374853382412930987311672787004415374682321434230803897230174673805912416076228615876254365693581921100233734145347807900718513025771238460497375744552870818582042163443911364268019746768651912113869403426246600040388143596832267073213588103286284676126740512956974686410682077499109727332344183656895746827598798657620804384203899241176980378942350953004420074636290111514289799618213179112293825352101329071888722705478732884185380932934745242850349441803841804949144828137549999738994547592486146012059038272647020350753832571144133261652588885795664955861887590118262467983893268401540140954303139201308766015410142390247579260656873098108761781091852198912128296109908455170735778967370382949574751090326877953277944046430061920681268018146968686306501653189584489189315986288596338601841707447463580466543937523926224952168917039690604825836043471149667615584291304277753005209667299415508312113851819893846834644264115163373993750986149978372621396852292057048526558212179878953738047030019485373681814828486402599816752923993431336639514990437035036233976824343939757465993873340331791422271837730818602240611266837507817816573560149448720971455601730574165310637092253544872185486164634881005733457057409487356876461452714959670100696133178601710969901780899554446832685972883307153491899647951922398033765258683841527323069787190370892619091550190091074070683350586211042725054109908422951788372393829442845341773473356844224204419109439634525574452631882395774421820424631093375517754765310628170618583571858429010779467131344832746395737883768476754163107541366031502083520635912243176664071917079605514665085107553091065334740113096454538234333583111394932404222028999717766062122869674968792782435650985185176936243476541286954981268881357294308722147411112800534473519562723927700424332923520131035882653160429796005821486852258300965010467130026417994041410559095128588968299059112537668304906536836574042382249132524118098681113265677843717691070818904873941086373524884766717904659046057554962178741137195333512146313968568927169468966410705461718734964082440217714296636576888502951285659300109623856699311099699513428030975024785002503629764416415202948961213351540139238469721907798588580469063346427803370401439907773217584364200121050986630019861536354251407710674019663450628402540557672427547472349621087553828327346526633649570393724919790459417866611156919118119891857887472476863358385546773323406046955240446766158572383567931582028007650416143200476210834868608661892069700196735555833309594328927002643940000724422793199344224315265115001815381605569203811496033070016926534048490213305813195400606885938436244110605173484093066578324468158233924536275450858906103778435496892247554728918886935868333597440505111948979483552664637943858705183123447409148170656336925399347715668472641006113083686801432072870863548347059319871904434999636206260211092688604667292981772722623159103015946168577305710297430961139905107208678447456728036974244045279676526872849544895419506603460977058883241666176522687769005167641312325972556371136697088093363262843986814126643443905034921731054287409489755922512602289584654038121150240263864550972877293712635464029094097781194846969591640878760246551714092741350577062638425378542886744418140216378075154973013991033039890606443794995787713827228828353289112294662721348469651466214371985516695383746252804393046806485018247009819500342374901546333386897087407280275485084031604003289504239436374272037001018238000616281615177897664352003829148192198504816604481476012657431984674733749113996466609279074924589910322810751262579501484055453170687399131992631348413743213868166214489976162770638833545681391269489809690344446411607404755030913108269285504619693751547303536195572876755515381190608821199826374089449668457435974414605953676120297268776239222447002212147859939893409000006618577027596633471973078187127293352896231626474475927318515594041163280668072205579765959043326231270763260983849958782452060652792682953315278882636212406520146157824442988363191704718599087961038992319321011158499405375605873558052520888985175143696431573325205299054743555407554393053697571568931617753923060146502614646786)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [257527470516024240295744000,3179141250915274771736566305281,2476177510334501825987165655554,305885979580639835958940163,305885979562621034839183876,305894981663805400258056709,113020539398,86176993799,110873252360,295005647186089369313841673,302259497341767517918794250,2476107384224474260752938897931,305885979634683029876969997,2416716485041508486718147039758,249922448552422044946299815446302036498,1822468994867658184605565194771,37339633152170875228693,696967412583903376551116235834102146798103,23041728506159402222755220095013401,1339511587485447807299113804552270948143644,168166328020836630327933507050521039390,34831632655246777520672,111949287969,2466271563903663596975080739362,156867484428278604078075700368811659814,3733767407458171298338078069291,3723878399124258614864468775491,32470161148251430588997,1377629194593440915545604265296652741775942,25962752021863695096846731642180167,454574999821002989960434249,116241961564,3763492480381300689685440238177,3733767409819642805337719968356,16771543419802633422976904548427954256939881135,422942683998660961331252948814094831336485093993412913002414248708,2436495720376259463439580762885,19959772940113096557003625862894343,23909826915584906826505,297423793991242611088888586,33649779844097590301454,35420667275173707649808,36601258895891119215378,20284846164662158320711406885868309,23909718829193849738007,166172485690399667443894345174160053018,34684040540910610682655,33059484033738884518689,1361288325845743537990507529104133618471719,4540129834176254761,23909772878986988360490,32321614270791040504620,304676756469138290944414509,256314707179050564649095982,83086648750900355681845256565642007344,302259497323733320948093745,37191554706249824998196,34240472037204135482166,32026394321216353145656,37486702611429177889594,470287197922664710911759164,459410703171527897864082238,295012731564574974148907842,25962752021863695313052498836493123,680637185043761743939122031412482794525508,30506011840789780536690616122512197,304684728561435151883965254,33060384698677232177992,270826834600862953365214027,85080734133502650030519274997690798924,25962752094399687247816819125556046,20203558037273260488153393256010575,28558900523671824005096054224491344,19473480443783304350011411922752338,2466275192452009768570666685267,2525696314337708021765824648020,2278068411928584684023234499413,19473331860751607997509928943948630,18175247753479394617092914762552151,19554550655029035052051464143573848,20203587762345888505617776184726361,18175109087267967144530275819393882,18661966156795944577926295950529371,165508358896220502141780715861920519004,1355837163944350646528801584442014871393117,19554550636890572713100167421432672,391706724409732243803738977,20203558037277688247163038832857955,3763492480381408751883483222885,28559781940610704779424570532598630,32174472690159508329320,30108185147923100734313,32173968282603196322666,32174472685761461818219,27451601799733551108972,34535655966782998516589,33945143970446965805934,34535439789602838221679,27451890065298370401136,34535655962384952005489,29517817271173190390642,31583672463447323906931,30107896891158669955956,31436639013189729227637,308303831273912288226481016,406215605132538870822867833,308303831273901293110203258,253902021312832249476518779,297422908529495076428682108,151133585431458815287268221,308303240906033340366492542,279289906697023172663087999,160190797836360653598496974723329364875,297423793973223807016080269,2476177509596668168808595821454,30911660032861337989466484223644559,35049271596843900279592537636475792,236630168396478300677392952305434891153,10385831787687244639828752843969432,493257378863210619048629145,113023030170,116242486171,475123491568991181428036509,106579530654,2317687329479291167874899317663,2317687329479291150282713273248,2317687329479291119496387695521,2317687329479291185467085362082,2317687329479291104084969755555,2317687329479291137088573739940,2317687329479291141486620251045,2317687329479291203059271406502,18986494603094353589504746850816935,2515777080644479546122374550441,18986494603094353049072791565374378,2317687329479345272643078919083,18986494603094353697591137907905452,18986554041144299977496730445616045,19473430906835082898093460701385646,20122468014151936351659774890021807,20446986567810363078442931984339888,18986494603094353553475949831787441,18986494603094353193187979641492402,30255578934535570723763,34682797512225863111604,221259105703817201315550135,221256744268374187360195514,299849023030893115283379131,32470161148247404024765,166173054073294370487970200780183245761,1399406601705732379865043327138641865413572,1198451700629332496592531133384,2505885652097600298778958631881,2416677798529620899475105158091,295012731564541987458782156,19797969280834683930549271726265293,14848447238275238952497762333561809,166173459780896683451945461498086233042,291385954105665107338073043,2278068411928584756591001932759,295012731618624756815860696,249922448552422044946299815446302200793,4288455219806740665758913663962,17201295883981661269055443199398876,388084079742198385351594973,2476148492572930182314990343136,3819512132756706274,2416735833167861145145346495459,2525695107773648276458404778980,51227231839461734116332298262019338772858818536579869083243494,18986355933258214423313074465084391,26043881732822558899625518589285352,308312981777792936201655273,504140958497269177328210922,19554590269110882480059206923523052,249913038346299138246847887147439756271,1274164743747807455120051845855763811341297,295011698492852656843920371,696981374102832883205835612903788915725303,34683139858365310702585,302267467019816075650634747,1377629194593401295419422526826369738511359]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 3138851003019929434399926959637214063860557941410714995702913760048353947743860800508071745401918589799326743424858672348515717892359237010092184562153990713841370719295060048126363856381603879723021127560238370734654376034518874429110916045638757413793587868962899999264699415068144000111311351261064039028892762280782919581419130998244056736580425178336151574300795739138107419688061333475498791624075825200950687571740136781038948393223431697294568698185168599357306816417139935336694745493758909825999498529487250267865255184045243514237713502517397460877071532658470171378904483916455979621172422331035506756486348614824359902216367275304732453508086519013505657662681749085257679613563340642331945329564464581863249309344000421614625100218619441960959734262118301434392457818919950134858533281955290987179722033190526616342496947554189463146783053548921329033810379519106990861547883010569068027835326977810553335948308830805379797486049400486240061544961139450427532475293059114991956663197219300797897807431894718307377964978320569455512450027409281745796624392609700396174592675083404482221831570051058289314594918595556224303952143747426191489976005433459349605821113129746424062459995408780474472500986494570305030315229889823026861746645866986462726021616385814544573666734641111272867642328983118893467843666786876501627694844411833233547830557094021915186410369162775469075745959318720084038529827928994983443420314590315816420337772800995918832933646150503681533794179977890399251690331211370028337217344776425381965291011511543054748118881046517802080672516883745065612650417039143878982303474705976656502306443774468244706749846592044923921364773818212133432260344547385570258926534191971618938925138593966668528102681982403588909019097785039992872104759354749984834929693857107778770161205209230384657004466283111000623444050119228825490536439522522138188792079811178558551817218731637424248786800337923361807773907243265527232772045457304052011895693571951829310077128253226622381843227988474062020098833868750818743754455238988659438311307100032589081440699746043253664779579919312757282484683571370352846352721718291220549583410467410990411891339041610422521062984104957296117614666526091407208355874617441013665458623737193666147941422609227955262194406919148129380185778737142579477713145613635574666014840114430906936983878271582227561564267993720326402016958464864746116650006438969047486311868614180059574656568388626139076777754087670112750301862154164429954364805496409163098628028411332095263334320068172279588641185465647284331985030261849677118927359008332898211249609284804212562340927986569552513653679998811155720486991129740380662103519116596643693309111459834566086814181324200532873954346282298186986980031554870518388275625731747938447913751528201748339076739245086093328405905340271658759348815738187789982947498553082246162069603169503848997298191624584982816138097648045256820233315628291178661336560567895128537839516562227254658342863934741856433475747385947934770747453147887640233374867620419571709274340565047318898554279573462843825345047478675248950558828026067380716543401759030641667258243644911272727730814310838248180931210094945375874029440748989829751319025137212612745451294719225226981696200585088298206512390244188635465197627391585894062998041398118805636460272432868498271574341495862379875512152338635230543820976939294527760838513328719311334875111195274207183905163199545145688902263460348798691584568289631934644121930813220836755715413396293830345156300777517818989622228624063373174258560872874914)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [473915451030958104606413824,1285061754857252193028265851104859466306562,2525624985795799388758018593798,1274152777855981196340206857957862945920010,14848427431234610386413363947508747,308312391481982578569745420,2436525944407211570107343934479,264782796933714012697236497,308303831273901288814613522,34978161647371867460627,167503012097160015910174668602534073364,295012731564508993519981589,411048357058066173695497240,270826835087190140470203418,290175256011325970941252636,308312391481967185406956573,3486308759976618446889656783902,297428516934256593191146528,2337483489923144791385045079081,28883389355890008650011861386040363,10170294133399294109311005329425288599973434413,3723878398533656513547049145391,31583672470044662273072,24339961177118137820708011818652722,279289906678997778231399476,18175247757106172075936802286670902,15173054945382028920159495557616700,1812561850579443046951595676735,163513705180270131314024230653755331648,17769470778161000238398614088029251,32173968282603196486726,34535493832798366831687,36306615475246240863305,299847992103104139846980682,4209129124560900398920000541771,305890702469599640033039436,307100218566825491315856463,19148892559436573398894741836928080,2268127411667122595333709861969,167502282059155207519075457077530661971,4107742508908418132,18175247753474819374187278893913173,166172485690398457189837095243128575063,37045314008291889779801,5397357526731373475494443725714463767805498459,295012731672674566862410844,4169536812676645622885960160349,32911838036754411623518,2337507670653596706381431477344,10884016037573033863086821208966237016507094113,265995560126495510560412770,1388516896887678726222996641882120607732838,275662537807290264305570919,1312271051200812572689651131562671227081832,1350403942564537833399225782042702287705193,307094757591989314265683051,124297665934282040134804722937205953647,27452052210267646137457,1350403944430539332438731522341208832808052,36455018197933184128118,10527215014732264968418110271381915346233267320,298634195532260971611231354,3179184781248089192591434486907,35126023839124121130110,1372184672503439754331684607323863545418885,286547741313379242513241229,92085353406985360859337301758554859696192067409039,295010370201167567220511888,34978918342278345528466,1372184672503469469728330842999769879418003,25962752060549764262578405214033045,28042438110221288936599,3549179592655148185,1361287663909043520254777381361671472125083,227305653569584767202825373,2476149701350653376225279808670,11151684885603364353064844955807477110214038690,290167581445112009000785059,168822178809387606603971444087015478437,18175247748639116095737558288110758,295009779833293012843762855,37192905966481298560169,736385646435851453441022134830014390995975022057886896,259947093583189105867265202,2476177510334664067738701993139,11151646761349467433062431771721494851997209780,2218654543006877775699351737526,290175255524937218701300919,123626479682905264308842688850356737209,290175846667452899757823163,19311171596153290128352630305920190,10348711021246370510237513185280286817179735233,301058541308287839143498947,1361292982525234388692270779564035243087046,229723062631075845329589448,36602375944750834128074,34093618750726335108300,305895130084535885419648206,14848506659397124650750957491721423,20852842772501821809555395412169936,3892234614885201898028365321426,4143813095423579347,25962752060549764298589608973472980,273244834714925284021343445,23041728512206245164304391738004694,18175247753478951895235145733313751,6253330185464374719849062744682865234132982933240288187609,168167626213903181131345639724951934172,3773395991840137655824617051357,696981372966780223431342817348940668376288,37634727000958949561570,3423140386208716004,304685908990807507532911845,304682366206947704148235495,3763488853161210035830299432169,1355849128051295143576266923153261269423343,10323273131373531958878941419881065943535282471914682127606,20203666995344106048413886427501816,15416493386690639870343116580033788,304676020545159103629890814,20365421138231644363140675460994304,23909772878988867474689,33059411797997385454851,34241282748907394602245,5709671416650001251754816520731342320740635911,3763492480381408725489834431754,34535439789602838320395,299849025120578736619820301,33059303711606328694031,2386991415807583766335438624017,11017880379184799049899801206293938177503466772,1312285674331517467654502774993781245416729,295010812923025336249750810,270830820106540948193809692,19797493857452180447155474391045408,37634781048553328579875,36749337333015270102314,81853414512838132497868191791520643158901425771827,1812550966705345696332317857076,28558900518836120726619945607927093,14848328387568986854730977207194937,217632326569434120623265082,1285031179043337982554932309686547303929149,3763492480381156539303864472894,305885979526585640750290239,308303093296051953671116096,2387032521352044518912463148353,2387032521352242679496432883010,276876482852898334854223171,4288379048182855850182652728644,11107110622449090978181046431350239041263834437,93912587309125650587803057245096615246582152762695,18905483819014842697945092403828040,11151712112846314364934975364545932863846323531,37635789863667294770511,36306507388855183971665,2476167837747515523384649160018,2436557382677474330519436203349,297423794045288006176937302,579285906007988436431581652728403278976458865303760303301979673952,2476149696628070683185024570722,391706724553847431879595363,34979170576848733148516,2812866950717478447735753807205,166173459780896683008791194393155671398,2476144861367676229619079419239,212694653870081251430629978591428777320,20203587744207426166666479462585706,302267762492004611255801195,35049241881443712377145271124759916,2079970197102013431823213237614,275661652363574724636480879,493671858133208324219337674613453370904007656660679965088390714740,285334093019179959473771893,305893063778893483495560567,256318840042486368486102392,34535601934582855079290,36159653829664943248764,295005647204103770776638845,295010370201167567222084990,144900699868932518063123405936810333568,2387036154918913922263687665026,2505882017350193135371082405252,36749301299813494134150,284125314881608709078586759,257528356446190115056555400,10385831803406085208803622436246921,3723878398533872664338930374027,90989450219108934819537271309831097107281927280088,297422908529501671079777753,51629113365320792527514832951923972078290371263589350361699808,168832483353067257801497724864067081721,3464771155711006702399519594117933574983974697663790373902924848731647]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 155065568374153809926005991394671418324901425779724000374474770966357317636811748890602817297550108563755754531674127870706877924159542394409460761084325779434064850305199025021060365658632906241612195571659689273348782114593500362044683459741706798749728496975456311370193163356920884939481870461407458193392815839760377379944447725899348899862847472246255538526685838436660091187358145289157091338515846467430015633144628369669032420235064561969194714116022534446461624012009338477218953904931480606615897675271505305539113607328983198960568468486567879751477573800677849478731365169747684316280925565440557077001373167365234534523057210117998103787502898825387866971333276744368222351460105594897728170855373735071794967839262673030452469411585843967862356241333818940039869639825994509837131140992549836787132832397834672463131087823999911302965948247311015198092259149357423689335966059650180078616076782471003791125928917568691355347760116670301383264900666825220376685369019480780705961043313581716274590629268257798585508539948659169650683117589009046659559101593803554876049366016937218239008937475605093596422894469937309781037217864795020769519172262383118054456436922081602040997245760532936842520796008747817769667074182735382206615262150368542134557064382782343657372224628024812713320489351521640036127797995495093334167801875464504770443365908853582849219436572645653987555755861492275163508371443685435164051078638687546313599665942522638079284302200527226307607361949970934475387447420065697773556710414611284059775861572169583486457723137001644510371335397289922406858847922931401182986899507049992064295639712429428600938742942554629108145021490448097842695106431633555269955070625936697575560516177537285974474707605379028304660182897787985956207448006578514364880962314158088889235121878029754854968517118854202727395106626398282100548805680693534417774818076026072285882282837467733970417357404124528009006077401039107932072072237391011822818155464953794063802767009112713543920306020201224102995041194197599957356009062788963481238466115606795069325113377779491635795271796851779673144285787666636655847688313448088497140704076588995922391646454390658628465300503558363621270469723923395538080793273059304704000830630582339968593267293843584887831682195641811830944285846677690848698836170184977406621137760766622827262920175421104820473244201739410550618846169207961175582773904102550287879995683653096994809802351762656665210925956429562068390137811554405210382765365394613623622990103403609409850349339251941194209823682092688501320731388231433380586442420208718174322874258027283874705893251252756885675812255607769032810063230698912383107967713664032880237674176494014096382884958589131976776806704066430146209798020542463788001271348494810967460819591950447935426589118199665462141763921637019795443177505207898542880328995572042020999729286434180804661730272666790117239852191738188328371300367666542802427496285521911110437915078022372736137549616700363065601076437800119988737123620719541231713530625507427091812282765231398764115003312080422833608634081118492435262553677983515881499363901212490583514659832179849068369182883368108478409757026234607716505673846324001192788634566635889722755469641034631402875827209211894010453189793431588917599185600716404195876520131292014928656202247850425421516223297968701258590580639728074593633573079590470916697429309224090764066384913138804551759004376340263321363419962788852027651032261165445471139408882803059174334584668587618012855572035079748816851757233509312619920230590925181454500214795763643285934951432916361175361892880611692006)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3723878398533602450560311924384,51629113404242043478784087897305026435824780559336080250148532,2476109802076023411421133739702,308312833285020260097529527,33060384707474399073977,30831481242412103922122629107848890,4169525931606219190899060119228,1260165177169609706096111527340017896493736958324053693,20447125209837665789903279863273155,475123491568997776618755781,297423793973217213431912134,20447125243692311105699123982931661,33797822254624552359631,273244834714931881091110608,299847400960540079474611922,20284826335851861729320266833139411,37634654943364911503060,299849023337181873363261141,22717170333583424771511195684869847,3882326258719940343936451811033,19148456740462739556785849406527196,32616690140372225660638,35422018535405181605600,2377133835707932177505686722276,11062509097488693951017125307846814380531062502,33945143977044304172775,304682366351142062699189993,34535439789602838386410,148891629596503200703171169533095122667,307104351286022947007928046,3297028587833333488,1852179558614034059635891771121,221259843105168386801932018,4594082886394812147,3927605124642084596,37635645810052944598775,19554590255807533195767482207246072,14848516562918472257706066060318459,20690444828251811387185888791172861,37340443892473248225022,27451944108493899011840,31436639006588096059139,37340461887071689807620,19554570462065679121506101219890951,14848328376687916608436366252775176,47815762257045511870217,37634745028553745962762,301056326888280691521787662,163514598081719703038884119346830710543,308303831273890294772242192,276876482798848542256011025,302264220284781502705276690,295004614078322860752017171,276871021877967608932833044,308311652477198167364376344,264782796915679820830971673,454574999820965605759784730,1267801733813949090692437677851,2436495720228649453464509323036,3525804362961725590651708675869,2169124850849731419436969727774,1881896165367509749794790807327,2812711000024906160495431030560,10883787348546466404762052596832577850598627105,290167581445112009000785698,2990941722028486155076035450660,10750255138477012505157297429029457868317202213,1388520223446579364867597892090951374804782,20608176124192823071773857920718639,1263270388335738587675477683750032862156592,15091123008167146522075523541243697,1312253104594410628840993263894911403235124,19960169089388443691848181800867637,166172891338591740477356867314714220342,166172810535768285987940306368754325303,85080734143412215417198796830121137976,169496691514600756586147933799960254265,83085512698250258351621328679371315002,11463938880508502269018927886364332913692841787,696981374102783355927101626057038639699772,6253324193306769491771056474114726898058657045731717486397,305890702577699229794441022,305892915610443749014705983,307100217017453055457531712,37339633152170874705731,276871612173769171545462596,1377625202527928139379635229735213636130632,90989360972566016124044022294406770196367661668173,5709671416650406791040807536877792238129649487,226095842306254599969642320,1246945477058394411630208291854482275112787,20528145930086162660426267171297109,89162127075854955547638875091826078375746104792918,2268132247813176961412035647319,305886274782577213576648537,168162757950271401322885983187177707354,3169350170737839209475057129307,2971255582984216922732543416156,1274162082695459459121602384152314448254814,1743228743095197694121862141792,304674690433802031716013921,18580935554795915843893107833509730,135596103987589133332327733322762229603,430393531643407235837728613,2476177510334213606610425714535,1285061754857252193028265905167846204053353,1377615235752155921332676926012001976391531,2307782597139847267491082213228,2525695107773648283055474546541,308311653576219420471170927,1399410589795486789484453142734697555498866,299840169314225702336862068,285340734711847580704872309,10705577402893847788494514410138144231103731576,217632032502421442363266937,2436525943521749829174854391674,276871169560024181851690875,1355841817459736097174335759142765685708668,295005647258153567937763197,160191284663678515975019082395018631039,37634727007558166058880,20528145916782813376180722480256898,33650104048291151484803,121638236387046396520058543284413929348,275666374730057602871629701,32322569069099636365190,2047307549851606683903408744211858228287368,299840167746955438483347337,23319278795876943828875,33059411971728812840846,307103760557867024074708880,25680461966938727552914,22433835080338885351316,290175255597014609049982869,3179155757435102593695609919383,996462426324707464600294332594615452768153,3179184777706134175465432160154,11107023470282343298820704027317838177678202779,307092838896418472949946269,270825949751560991858005919,23319422911065019684769,290167876593017188353611682,163512407106055497606972960848680130467,20203696714369596246749858442811302,308312981777786339131889575,10750244247447510230534016725431422964482250672,291385954105731089848113075,165507790493521178977649623262367127476,2069076316738061166547399852491743299540917,1355848463680854562479843339527587467433911,1053714924651991962367140609291533174364189976364357562,1377587318962081365951398363823686744348608,299847992103141523242325953,276871759909884336914470853,301050276284162521898817478,301050276356224514788038600,2416716485631804297076852037578,11285211653149601085011853762719603386413291468,2426581310430314849715253254096,850137972757213428014033147127818713603703939916994527,850145281915677006621250449022111819199464956506773475,208893002383307877031411405219542953136529088349530066838177577180600477426417348504819707,12668222683343829469200769453573811847286855679]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 7968090182710339886426777080757920688777444874801317937070112603946484676181848522548747205172041347427300467651219314390149671629052063297338914661381723039603078241650368437213810667115972285255949252777687859601446743409281710309398018258431671930483455096721630408316765511784330390277696730492412863226714777543323958215075269679541731558455864894306229055938489485583339628815022245620493418302943200849293395938536431339062432732553507475848109115160118498285797509753842127029524235116432499356058609988091952124758309744355882934780126006414936530262534158984571317348809774741544027896279369426818603546573292538568657407970732426598582254988047450479526790176419795402453116991113893422482628091635625485883284401878890474467490221726077573573385977038604025764383155261786182274152866473948309240296881356929168512914998978986082635873524450957684523607825437268457556529059499972297907881455307044989035815789178279367503660135755105446785901426014135096710388576332360272195228567766038073882189288756186000689977341101787807262559429240630164133194609398815264732083800465146266658204268090662536139447671677657246779444934199334830961614957924189959797217316923001078090180736404709282391562968667333523795259128109067792733301306476815826552309582847127022378198805650148484866098245615562374540709917486974954205443095395392041226104919489764060157679498842400342874655989618084883023832021347195498264305005987321857392344465627832589394243028139536452584795699879262042289829657887152970311508855024909121704434878514594937113807647968508591534710500622996929225517493659672184108414033635214417344236082919044941248025733158288900478074794172703276873658295682263749408089621447352475997246645732319967057707995765225167214261276752305924210840984600394549717808624792250443175374950969193237794265960427989763465692102372180415498956730361495817140008027958944172901683824434375242132836361514299500107704879154074964050717198372887085700643835803525845705112041560423628605293644872110652382714617240083588473471631381782534799290514648107403772917975919547273042038300647503359687749036673054557984653389413942654900386406109916460891381613023216971891581266885509645893049716180472142255310744529711630264851160404635990942395292362266091421919137399358662857387599314675909224692863223236047032024163806807194085822152796130165218911117996318571054296342626073022481650538134816301837580354163243344547109815929330877840192359522010808720710903068816739113962387812384904995350339390426097588967411905476826078463667421381535584381375887385927465639495126333274757005576953566600096001608205091023897761535357249292474007896681980797609565358120628798053464718926655501141739396650562483640492647134273963232234900220139001573426615276938245851275624848616511378162804791414013785015854452377360574231669473002262427392002822145380032326591607516565546140793167924187308231052319857858531065227226493809713585352021844724487417652052441726175606352727890383730558573224969299533562299046765428739654555622241555269943305748412863301285781849441487869301595121058506583591605394936265752056769959948221021848091175510568719790689345342760852145890113928800047036079039992022379010885605249919416406479734634103173413278155000362277023276444008494237641859735188574943005700880408688440030110947560451977049949408793302537265723560245399186838135498464526140488775402938939701532072323069553126821567391364151084375476798995743048385264717688127828253703154436117745541711293)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [18175247753474819320144083365468363,1388511583788788598091681290216602001545422,2525699947904541684425098729680,1388518230497150359338124037827282993125585,2525699947904559663630645041362,227305210955813391914637523,3763488853161210035821708482774,4278471909355921905637561997528,165507790830266260795410344095904504076,20284846164652564932834603175614736,28558900518836120726630940724336914,419653884816244057580084384513830834461566717536435979452885571866,163513705180270131314024237252435712283,1344956105193903735217760835928356898543900,302259202175839142352951583,110356130984212423707652364366750628136788221794600,224886916450593578097121579,1361291652161314666795219901747398569433388,121639047792381356187881046384966441262,30587141479201287769025665852938543,253902021709162212166834480,11285364110948825337240557256136680387118962995,307093872184388361979369803,1904778086643907935798707160446680818467347845280248669315423960328582034596206988,36601078573765005449614,15165889773484202179731425827804059083551283602,232516856279773917944178117177096666055996686284986998572549689337977299179957,275668145617477685215926710,299849025048558527857072567,301049538324314381729175993,295011698492852656839760314,284129004662733820374686139,3723878398533872686337485445566,10884048715314325499616031152076195656101599682,4558194811560860100,34683914569881133914566,82161009804938586821200278362905398301117533000712276582537673,37339579100177643248074,307088411101245885639858635,2198841455831238706829390715341,270822702007711306288634318,20609434030870870231221686102727120,168167463934809637964307670094965447121,3723878398533530359980925163986,310731275093833724735396308,1339503611224640976504080513083081382500822,168166814897702316682608674581602179543,2436495720228649482054496197080,284124281611710407660214746,2456268905473147156973986552283,1350402613011954167762217370892359016159709,28383000793182165176103846126041242558097700184223325503935082789947447774,81960142549406213036757547060285147777208137697711668968987103,79549735483017727623444603921773403873424833207037479716035040,78947133716420606270116368137145467897479007084368932402797025,25560142364284889670317186948775069789832902709748638054860086353032135780543167142371,78947133716420606270187150858447233222483280506130791358437860,28383000793182165176115820208955916423778025914119431666689999478437583333,78947133716420606270116368137145497599577469196193125758835174,28383000793182165176115824593996100755071665334917781335685917284921186791,82030480414987202268720061747164587323329616903486606163892411935940462161834324506507496762405689832,1531978879875329370376160877785781974807672863549229810858767107644650590597090566722130483692,232513542497748299734162297523270536608973888354139980325859623926466175244781,295009779797226828402891247,165508845783010271029999256279255357937,92816639165829272676483830509439668898522518591988,51629113491054146572700549694159899062208435571217867894036982,290168910709783553533024760,295005647258153567938288121,1889955794264604391504925766653260202930146652807094875624723705239807631732578814,2436487257009772158939582929407]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 16038599730991157878244111011200531952106964546643386911949813559679981860644590091037769793051246968031572972372597530188641545833706396238253480506825224496053044434726755261507965628973012087793972157596278577570746582746542632764363798947276370976644920278710434770861420416603776168589610041573349351571507731790647109321789294579353037058515133977727448538983569242192965709955871766559191420892430354184879104576350837275592076875542837173002682899383765762407296906391739741607560618354561824838209174327558604772279322997353347853360423363904214363013402861326102726436011964283340363702750756361364329355291768757428994893357627380907664602108214182983425603022245251661308767814737774862933957426583424296078170789009493029708791917562375860581919716483159059153595862444475518596099045187977385555838886664597865621580127338693180918028397995774893730586176607496471864822890864251903352013320460151490279549192941723128580146487383196257195636403724653116440491678275388737122428956322694153289487589293388009083404080098382898685490819745713255398508848721946412732462488308510388585702915454596291208198901121925084968138695452022970612292021709164684297285580630396835461902853663584388429904056396319671087939618362109675332936455567318873655089200833552767792635381223619941559612825945266727128774971287735153557254911213414077321338349185047778127129515703151709948232865831550986577135650716201137586313345261325481822993361222698541232423547371460051916337784783717585559915350139756553039102755074412815598155030724406870914643910975414088304014872753673560429367029125053510972502844814108616958757574638683104157805441689335769071785057744903497297589463670093417838299514718377545745532429757338114502215240193380243037129715764230886516569563653761785995261276018171829600071566525847082508952994858649624540923405505218568131616307853024055252492552295611515676477333623685272245856321033323226804031359348869952080067712807490373454981289616848178239376382988068359149038408498747204284041378180585798100296339534948865238831878133146560843914723901307300784008127057614440952827236719717310401509136817850767765009222521514472648193446675528387318482256209646786762584879822976755529675621402400886751272384112533152992545164775996024209229368435400937805697339302342428746346436976895015416101291293391590625715922038937183946631641224269318205494045064274518037242913169430327536357202608193062991057616194628868901847634812454179081440846169858410055428759180206369367652475522449059770122594851646754523886807296359164475865013318815196647755336254049028032330624483185176484744631258293528734316794844701581311226367821534733329866640582637359435907131450456978311380435080689905536714220905815194885570504422931757544989844119033128254393675626505795345226093610448067704517906926802623689518733011813471899484100664587637976217213389092301589321913995692247657426162835873585427566295535899245270054914513615948320061630177729992108775923594139142359083951476854074971431154711107152362710257965667820016744170021341783988393666956836999283584)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [227304768017763045266856613,11151575964006657832943178078155268933692496553,11374403744907982077823306680957871497353697963,308312980876996044913449644,2416686261453242200233012402862,51629088920236003743927961015178643372935921888010318698683055,411423549740839223969795299880017903325988399258962263669586336434,31732093114755835894451,28558900518836120564490359022721718,26043881727983313431868122499685050,1312271049091154754894178158963506477341372,169496124072634788762656149151955098301,19148892559434359068941996992371390,1285058431381406546600635023795241183156927,11374403744907982077836604864973632418275465920,257528946742000473761553089,15091618231338199249289855363881666,2337507670653596743769121790659,31436566948994058132166,1355841817297328230060903296531337205062344,3179184781838457049551477840589,252580904543996712395385896879654738641,11374626970140682163941363860743966416466221785,696981372966780199252088483218218273381083,11107110601842649133228726528562085467170609887,308312833789489389597858528,37635645818847963880161,2525622567353521822651808226019,3297028567968914150,3179136414621700494063994936039,33059303885337755949802,257527913670236370182445803,696967412583883564673603673563082477542124,43403303841425493701270049739823206091712521099114873208465592230500801265,270825949157147413696125683,304671740017608549830269708,90989360972564021064818550893543510807774991555342,8475306869099000990195500791249246908032293647,1285060426521781496099354604543642257136406,36749301304219057396503,15416453767772203485967539201743643,307103759260823717947415326,307103758792315214134287135,307089591692866605198646048,20122260003954167528436735651093282,28558900523671824005078462306884387,297422908529473087269968685,31436548934595548846895,422942885160251421811060100949939668143397890483132475072955980593,6228816243121226863909629223116287410403103902066188360550,706470170937803101027957515185555801245373750073695083,304685907117057158765910895,422942081396894364209542775986694826927167051073532929703370726258,14848358106592410567265166622006135,304675871025422751274802040,33650104057087244508032,210375525024782773476137860,252573928226992393678359785033706675077,2436488466672903017571687209890,301050128710209930880228259,422944692965551213175120085657293551951325727961500480714895694767,252573441568105699873661650736127024056,1312285674331448143008170380752304274742201,287133369458513521128449748148562959292,422945697301828875044042299383601265177952304338371594960417758142,30831718941419152816609086880488384,15173054946590217608693901331045313,2379065194833921670372786779008946126157161614730520689223430811321035820321938383,404843138498764243605547523031786986886927989768492463566683446230,232514868185834405151602048422842540958779445636340198594206812093359749766123,252571494337839955330280858405085027308,287123632921345231827787419304745278446,102809362426748410468322283916180969705459644233417401920549818834545609133208376741457644212114594811,1137536425560670475501869138037739855687663371984575487]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 458598744427099729889329422205143905313368203147717332745990098345639149149231053090932443616823091983226902321398845350540615102798656456248391389844449189267367534071756928044595474776436045126974846449113285784734805407476431612374332511754074667928008987858311391088498838628201028984536365184627410144612793398015736171909112109062501656211994394933152419390249135476952124345236351358670639641181498411359692920711381539982618993952675451129101345120984115970161556000617461999183406991117038299344301612742103747775449873948109395620153894791150884614412071252384261641462035329896298049549883467729658465838759034624434431879567806295665560917871526279779483278854730408798425528126201909826139180410744881954795556200835626900993210985007986864391608658930842708263976957402019424684025891146987628414882678445426039936747077199647092492468492792056202567682651870547256666597727030377558824648147072275574434950874867589327416462060284726825058183323767397806264592619564965864769962573229539507251682036727135999390275961397382733467064198128613203609414299564422761235070420193398157167923164139310954922689189980652319875383124554992941469354244030700321580842283295955258482699272528125739189144166319246075168485226264412835481943337309929273600035810771242338526355907881365636496101350954814333776717828006245963808523993561431834123324443815333569385962430996619355960313749229873487764761945355968906755857559839300785575252074465345849395821984158991984384592862785862837867062256539901519582210015582288944300820885673992534649995148422043010150050912625981760905382248685962903526575123110319397611444439302455078715643245653802210224591575549618261321335047583457304502574451963963019133710755776678267627774661880271827822295466627265868306956238566516698019779530360253255011920504624361951581828500828595678746271811597384443032226423777552287657747688119829391427790302846521392367024368647158744506213598299820566649834126753701396091060115296327013926832905342290957100649440712191595328026275931223784219718281031049518829450599475948471305713524756238305032519301958599055709762564201278222085869311168090918340896220531207925101234011036267741146888613427947586620010065881752811868218565265664113256248012666703551398601477472219708912413308391344006979213673605560040879327455411126232968993725922956642417613091437083549690935707758089893386904682290357306429367758974158337347065173830462642634094411875294710530137572679847628531769887697565385091559695008412294676128382543227242983781649093354576722539521371849673733775899865080155069048696193631520701385635741331353819654899562251840772688639440947896471948505403873868678302639088671715757177199801446722943118460586240720087340265350829278604053125550949911400347475399922947257482912675190662978192696691808783870905524357536337264243938539131392764070321594561995733723009063814628729062446262049505853667152601582085712949281029409373034313408945249025543369742359363452413373949622219515892059066458741893008819142504422854485413202856552000605044584954959551549917031745683446255783889623673759674157148172816722154469237530631029869708278198109038880753373)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [257528799204034895367740499,257528356446190115055901780,302259054529800367040470101,297423793973223808626891862,1350403942564537838235371818403174439132252,20446778552776890976761374972976361,164179212059802700133947397416668699892,2109697680940103650995024862454,31436512846421143690487,155534523924362871425884839226967399672,696981374021465522821229679394197735480570,51629088884311197372106369108543417421145148052602754842926331,51629088935201780510196406897584376059950660009287067938757884,51629088899283916271152136779810617611115288518222869762579709,51629088917242848390674271838697496835532974263754968850668798,37340155633507915406593,27747164064665387048194,34831578539479455079683,151133585719689195734473988,264782354121709476276444421,259946208121448173377920262,20203587747835236895483427947355399,156867484299488103833085327852225502472,285340291827831633759870217,165508034338052762458606357238955973898,425564321925098646422985995,1312287004208520621516860181269978495261964,154207811066227980487726100521938656525,169496042942964940166221211489263230222,10142413177599551355144972179086608,1399406600569848070265815528536956370492689,11107056169294772096056815000878706400920673554,11107056167299712870585414137619317808250559763,35049241881443711800614141754645780,9817716331555491848114816317955349,140908553385004486398664453036908518679,680645826567266807663659079811692598664472,13471207395533743128375532759613113785960144153,128627310138182612593645093906624390137673543359770,20203617475326896603328447956983068,28383391779893007459911035490600105647188011975946027659114530898833218846,20447125243677552503372092449529120,165506167970094456809701021037665000738,2466237717670549623838492695844,295005499630151183516179749,11107110622449821006313761414225733773810277670,1372184677047283867656652486919145144261927,308311063262366074879843625,307100217071630416103644458,2545513032424336043826134097195,301058835699517911549025580,90989450219101623984430815857923444472661380242734,2476177510334555939558418128175,308312391463996776758844720,28558900523671824005096063351299377,307103760557867024076676402,19554590255807533195813662232485177,19554233678300153738653375117040964,1274152778424057055316402960850227702865222,4129922732009629100674005245301,10385831787687245000189298854501767,51629088884315947252427694543027579396851475972416636623691158,422945496140238414564235190802569922797121097370095103827617160604,19473480443776368212094717383220637,6302292200999905418578334954607262992621385311460994751916,20446778557612594255219891671801262,17769500489930573759258854502374832,1285060426521840917223159052494453521685942,5787403645439567596860545939691354805597131082246664297914,2347397890422140329656850390459,307100955878227854523047358,11107034389228148800885340383719940410578902463,252573441568004149662038090118461300168,307103759260823715799408074,276875449258699078823484875,8632032662754470944419705973442572006786995300586167901646,259947093583189105867464148,251482546468226288100482518,252573928345834637449756260637697023450,2416686261896018120989047168475,11151728436429093929580968670730965380627242462,1904776277061067965750656108192843306183783674709933437900594853644652291468205535,11107056167299712870585416646556697599286255073,90989004122519247835835733167116384949295912918498,307098446130153936842038755,252573928226992393678359754247381097956,2525699947904505627032187018725,301049538378357577257623014,127827493559367300514911098624428127602602136690459316487800449709731038177321629869055482,1904778086202034357266154362937324429355755163220648202428673956963306725648014843,84574457414332322581359528774679520968492061127012972063792639]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 487074032915905445821279023879194974715965318451870070564094801827529799470838647237975907893533597173078082058471550140177271485635316236006124873349234382417036993583263447045109083836784725579957971671225397025372523361317457164473728631375167113098292807478221263077619127594246486605258001031158785331196707325655265092223200252883842218245631671808035439126454032194974778482371242791954263122079546526010112181424481553343468081628508827000012039342139637572318535719059887370030353391924260962930924122223067695623308670181307318523759883717130267164338288481642159914981514464100775344730101852312732222313980296687976750213697895600736213749526139228489540708854427634569494468780657993143614741432492659259057447708439974027620205502953254592074956583694541231841742584268385912616047788546347798703499817145481203071706697928335454352574558881000711710688934471265136080488222666865507489749125440960156087487826374348456131887108284292859751363233372166734492126706807832854068761868317753170113972876297528581831774090967563377012347038064012948496171726398091242045117810575526641017763489580325673885641949507103847761945211806074196742176469897859766426708839817354002770223259436844901544381671370556040658525772125545435175412726718559776889992702713504523547511943575551250053548922065019239172626261757533377358539612965782913305795885749546013839858719530078418505394797548681027565611583538105612762066495560935647869404273401012066725755775719385503612934025575922706457708254827114815564379927532692456270972212229300381529587494454665325280804594429751341314762806666229488520950302334542136493943983373870336323285031405918460925997875859324409295741760625774106169179951525464517323927137435710427081821308431718230331738393096794743773947582889591123785843725933536218370159592620170628624456902136998774729817907107993319561048936148412330164283506835471941029979334971823089634614802059579759849071508159801698030946628673557034333684385040852691773776609853518327847414030236611562656492611454147212096801717673077472324565726788691100663918334579922120931746526041004856671110846075730308576127645189713638631332146774741317980961039279884739013654336350802171009190986860808101730675822974683860719971097081492293707097880120101170741667109516350150834881871336548137159701318867670792321958743938841745831233546298328049015774737652628824161171546705528183865303111202814772460833430657174053005602179218961844212741687945570874621240138574518918553770163463591121147976200149449429622614165265304992852706552293639753404499932785251698954999127361824842586110749104112618469142485756071178068469551788487747381841203148835074703440321979567859391745429474396151326113855829144552780236611899469020836670685496032063812617803793570529921529979227146801843619301796216896543498986087780777450636201528234415678780492232609041601961632064039451547687598956086284201937951074451884528866384716028425810348763558372644481487471577555694784072673882368684296059004238838058311733231512647189155565203253768810462894495112969354135290112536897774116416178123446850616530035203355243067223951423391908818162298894508093927618590387424427593796639829530144297513226209306941110999041819724642741258494)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [9342835202959330963773665225839010761128579193499106057728,273244834823031467629714948,299847252377682207286140421,2476109802076023393826263342598,257528946796050266359766543,28558900523671824005089457423031825,2525695110135119783458046680594,301050276302181319259102741,2386991415660262021921964727832,165507384894864844945265952432606912030,257528356446190116398079519,183777976041308259002785312,2545513033014703918377827081761,6081663742834792638150054694762329652501426210606918999590,290164629966060217620012585,89159807547885217200547400462159443854839030554155,167502525002367305317672434099403529775,305894243776030252389768753,168162514531644387338627932646847159858,37634672962157171809856,299841053190673176907259461,36599511303498198392390,6302292200999905342353088488295511259869146501598183071313,1904778991159015348446284389335716634899488800203634525960766898196978252093759058,1904759990927122888429128651084173721803643994977396936391744799727654003381542484,28383405259861118363972479866351749107083058600093299493503771327549316693,307093872112330767941443159,169496529740654458443208856660696964697,232516855888782281637662555066249788734031326207464859876077135879905852956250,1742414548764976425054708362154216438799963,11374403744907982048112745738108744899774717535,27451890065298370502240,37339579102378276298338,304684726615631593969065571,304675872952972190299070052,23041778053987071111786897221492326,2416744297419774144186211933801,35050153013779239747428864910696042,12549970983938698202121509910821122646615415018564881156611304609342006285068959555992507727945324,2069085621009077349988403161043228683050605,3723878398533872699523302989422,299847254161309967449890416,304676756397074096346537585,11374741344233143026665970424520516869722545780,1246945477058265644105457859242567621484149,2327604149306007803070068760182,2466271563903735654562407259767,188998433555420563850867729894573584443597733440613571736334627362835306451266085754969721,20528274684314352480884928457842299,1248237134634422986617246273458348852524935666635153023,301049243176385011509763713,6302385010010440304741216033553454000556257340604761448069,167502525319324692124102191981284433544,20852803126980523401078909984087692,1350403942564537838235371818387785034735245,168167626293144642125350187736642231950,297423793991242609478180495,2525699947904433569438148828816,3723878398533656513543022616210,31583672463447324008083,1361292982525135343816984098966796717661878,207956492793932798521286329,1361292982525184873510027553890273642749664,736385646435851453441022134830014390995975022058184428,425574947808184233476792047,3464772795389947734522299082195980771718445826491532565224509940866965,23319422840687685443479,31731822944967077961625,422945897874749479311804087182126558918859259421814950568378933246,6130718568842315302446170724552670265354533265915466555391]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 252078102661854699404213520945900742695313045734129228774155319097615758681773091421234130067777644811198875281117797161143315677434047389042166273788884838498584824174666005677319146588232211542262750379123952231743473683729280105214306178464559051404516704352931737927104722446229778756300129559521473580851021056114962144778533706563848463982526764635778512481036634764222669678076936208789768040987308830861695941344798066542889534201885001840281086098757215771817322784890359927143847247812207785152850732175133263828653906093360459265131808130269128322356201691176408302413611126174939311035114562626371089272100920922393528320763424494228766287416156560099784135722162820900354699006526858271934426703999415859836025620507646644899717389704953859940781994779722347308730148705052199807851092728898118242648736502599861514604835825848075838426068067845561888773334659608671236871477692532957506562258058799915975838976624583250807268142864162791964854723022666445265682872950211139044673933960548424060772573262665554150676631275057609022583611327284529468208149787528704439474288340571579910988177079788792636607804210959347337543388444874822273246579840839585523471049454827413812562395750342528311342333110700815419234502615367535611613114981810091053886121067123564963295132699545100436675012925239903235533794432009497688802851304806693483096253492793076833169691050624546410206876220363054546952194330139399825135646454406309172117871786657089683548932187630394900328437544083640183048586663966692202415290722807149880988775397293882207776593964162439126192490880013123751248085113345632191505985563974814624566099326132634238694702638612821518436018349287439866974227096747783999074910054543442454482668155172171487479770938707522522589458069233280537217751040856190531135445907919550216601126525681795174590832525249171050844027327418031817607792884799418697888195087907410832815707608089983004769879458976937040386606003360780611069464856208708395971778964187396147433346183154075791952812129145061527260903009946876766537324799005146753940026126867101805791741847536716075394745296088876656773985850722476888063752494305487902300879431098616071456041169433329065329089535874354844479466786790198849897492798756876941773165484675000169553249733880067817024089179060520716411998098405752851122740054999818835999186531248306897911862936625458984299139251787345825222623836938330885045590599258480221322820208071464118248013329751201552442999471843993041444947863697058127329601950367328182504555006897562529366238182185422930790938949347212282183555974689523814807860616647431194815744386252855520998268966539339122890603240084659402586860003438326929947229356068655783219613361295111904619060595331184409687017567241933578670419069706125829319910557956247385817348075682741566704109245080760671932395605443772272103648779213286172942742945255574655785123137010497185990358456383061803376158684176230310983584047014736997417350485373642777954072092527059287881625665025158913819484870205360605686425878011029196928184036172051157887944896572797050820207980347660158031865719826195008498550236934528712990394077294831990444730762474288858019112159341)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [20122368866503490612573702165143628,28162522425044676032303583071166733322346848661304160887178409340290539704,169495555957179868739282906468790903050,169491742517500390289498102906247520526,422945897874749479311804087182128749557802558748830987342408753442,159522045593019667945372442063025905957,20122408554332763957635283871375655,10884075937904734167040320562341243793654489385,9817686620994548962959421720011050,1372183346196477345108314239945488423231790,1372183346196477345108314239945487617925423,152214456206952561939174475619861995828,186110094013833078342154258689424597313,3464772798805475743229802166096064600458790635174132784955619567116634,7725079021413163648362243058130422701068705432878620058322480518355572484847903582511348802887431001251553652,379971176228711580690880824118904778312607953226814818261570885342528172630396,3496093804675567896443497652605,1760186092693605759953219320986604516803005646927162598434341064050675277997691627748890714497,232513542497748299734382985863179581291446998288946009644974931296686411293059,276871612317917347922944389,1904778991159244580402990422229899298751888330980836902457002278991329257676677521,2476164204180808097878546817426,93180944319081497577193162965064033951814386524570,4679301660107024021857283944075560821925079130141656183773216693796561775277668398189634417304034976421683639,1916635131970953901424248683782739327754680,70273941088963259377067101469589956668931980640169847721840476359992243283907295620849334370823873023]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 20360039448951091884888419317724798578505201034513142493739676459793300278041256582892483787794143622325811888216536213897234406032553476760312111628926381272879870262659812985825620383266164715410347262273725256786274839287811800177071664106046210418612755047366885482561707661194884538053484354215295340440824760733626415018752475969439632997273579488576046454761245005009547493562505111578539197609321182727790452351912176092727284905181781038140974897820206477506287671517348517555549410167154562459220416513030328114064629230686475449784288955709221221526359819396256786908844988994045780864637002842901666118683676978779712540652225323210959192853420007538069856452859434399081196073809559819589394907370082675380292342262598603252914647472359432747591399611844994646100451984160457816237061907683888106576050454969019785869976342305720871493638492280394070789817467389204224957831863125997537992226257889176308545292516649930367201947006932105637337452084689257421512290163145875370408769252453337136789367217913431403223472496228885801544172786917672649199580407754920445905836755767016249967508139971023936823628100793773769278592123919219590810475852873965780065456730748446794012668517928998481436368610033102476409740942659817552438652255370335944441389216408278009806311446364263561825945948887056097520094649819501100168284991163187279178415826613592129546583057860108797236910642654927579005082847566616770538885298294287907472953148126962568884372230696842807195559647347185523228404116250733036607301251638385433981075031289305778556463129273765349163712848197126341117935231751957201150574966903562237012551183000749425228786238877525809069888171839472214943525347243639067842308250083179872618562770468315781108382621071277698255824008933952569194394637073873362684596142403292998383129977198814127363142156865513373682053270185587601237009694397326868284587585481901361331070262853737977202496397639504006662741944322892317273704134106853299978693215095223664288840067498693194351533133916137818238057236152531391248164598714605037810569080633163415408956140998994117580274629522104452707476618396544793398879196916079683220073222331064881089194627417104781223905490690750065570076350886883331017876700292225065506561294656726820089811955171202298793134295054204461856834794158255088365590200102407623058019820095038680841628314318136381119598385043792228842462532139099957997189029759881261742527565270190021272804445148214580169448491360904956279246911509451604427561125514241077637068771330322023849333773666720068166270009441596951358611066658927650287509242210060926121311627984277189138194062697447599956573817747211478057082141907167136227762805130204642703214766301520950510041388413556837476448846636533114412317161342682755681742963682374356367230386162873967810521035835082769219527603913998)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3464772798805475743228705950632407223485271041129318837423969462559347,28383000793187388117138396286141436058962273225490239370975469393354171014,383169562539947324062642541352459464357323171880018642,3723878398533656460770491015891,22828264234592458164336694445994209788098650842302241566167510405591495281486707499738,20122408600271945661452939466941165,422945898291684050687097894364307359841705004598425155332784169906,1355848463680686174829059066782503426401207,3464772801015015554084817579502603768792464875202646033110180790444984,19797969280834093634738913020617661,81852522199867403376532620538865280029753483371455,6204290328887506249018537481807106189234929218832547259336,212694654236540526576022376203923923913,8444842391718434953766556312370992144107515620451230464840761687165971959083058553712489670681583,11151712112846557862794987418556669537401644019,11374757677786755202008910901901701267931210748,1747849761066185279046039393105543374349309,1388511579732237344253419463502838135006207]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 7839208828594916303865327755098463424209185652050941868846705649031208282480088202121005189900759850840405610567237373276318817665975182635367578319088544497803302172312809672368513175024595118727381109972693975288383177200176508181920769340926378261056740670902062703274568631712197150393368899957008467626412892414731624183586050652899419851224270346434926623207985049594421413258892951876477129002751755705121272343444258840774691584998498117247884758959872816083524497089437449840528828848219418428814191338488909278493272742626124068487265082504467612684838801870358679095267326807202111154672133037727077029202590405203622620398724577019496529552514841330523271942308287120897107485845577640729051834494069488201391486427948933840120802236000094765944461266774416202518712704009292441195534966158160212165554624072672342239606597364318258682694294603172491130791445749771728609255478189599517689743302108341247519650170358664833217710610220836143496507298094763184564182447034825690345807511779464770892547526951069612756809018688298706040304369226522254927536312718601551448240327616234321977772337743329596634505349145519364267472080043725503529122302087943618532984913429495906417942228248846816583544971236222008097880906159611752551047071821866924197441159193789372074486495691841164976793701845458600111613589226519632737998860417674016991301044124702076650107800694866301704373161643495124746784533547852942021334283951575459739224835513979669561390960546256218823168049543370374674104561798636650622129695358101239059147082968269678655554125069299114106106729165076656998380292113668134384957766014776760765504566279410685672647857835935793010168361567109926541736378245818809762801641761339634404635559981089668977331321933681479710263097748697247302844073121131578013240996688049615839335292730391681233252553195967082923728786129741500845355394248215728781294902974795468098740599624389710269295591304297608535624133154942998086756277656137277714932275262161940722853333487484229723112271554286909562534082933109654302165717223503232471177752198982213739110090702314548848772720900576334609248139424678995306522739765474191620616277137230145607138346457673504121362911871703215972445209127284637446047076745277506628318353359303258013612432639974291709786714103178284052680966487234663945454829820943250777060207150153604571522054481584728407372777489110376654762233114908649530681895837096138556559705345584273611553033585569878224247768651900896274356455915189137126642658111309103495811072552790829340881525885840425613838710439833318761886688532970257969472196001567197738145211410184053583723234150019599359858179656923021399387567080477041177981733514439242779726589919092824315657608223460283570522643337251101834200776167857456830004668582330011022950268952)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [168166814897702321110854103780776813670,164843744096019576655936926515285468496,422945897874749479311804087182126559037758323739859116640883877260,19229834001948184766542715505780139,164842770639434912129028972096271984075,90989182446792464741976810271035908299125010376148,422945897874749479311804087184122834940395176378231785299844703731,316485695048944316015691954081074786922825411263821152320544498763636721021400930752210755294048125179879004004328959]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 62831181581890418290906979986175749431257240898185169645730895260582694872245781460279946469752470216860660767412829412992874343176744624433236700126518046548015499638127475206888012883839804411139760018977175775648057503738847377463096936396385968925787561270962132801768996176967596142866923407612736862987666273908636740891090472136289799584334731646518052718080310647713925862572683484734949904702458282491719704434943029542434376732223260564848635446395874328449988982804069490858544215464501473223288366301473958474225177916618984596112123964939219488341319397021902917877487376002475087411218320707801445915580164329778121399759106842187131173853715439923943352460003406472574830245605950972599174289999875612655652223999983832865941679260508754054264029574627571765116555423536854604908451520109810876402091187355782714599402162532827845559312547389773279093393913612691583284974120389747241989751218273695320986838521892323163396081554822596444995786093498494602508116633762296503546766824101442477790259643813910864120286767682621573261107379253665618675595860429523325175814589837785214848714739759444046638651692698174639246838018683775461477269462745807104243312519880308757632847440190717182055456560903228942095866966476572828787648775479178086629644478144409869216542229284393058466501196538356038032463428352002111466171729106203609119978826914008195020435707682089733900826203964556226603273191277894110480356556525981084852083877815762719539870470313331401959879748836627323426277097894672923940878726729034180376048926359657686803565275174170275724893208227014925206404088077426716113600882635935178205356734631192603670967675674915861465519553442808313843677435798283423727245021379572551637222413446829341815658448710030057175156596100518032860508725792985498394231806316959397339072529920939873994892115024221466593786212728031529373484571348311783246445721769017199920704379062825825040064204154372153322904709521402328459617533477627240133929740589066650885264578373798535729161028349617747358487490986513554495391087398717704944630122033010503628169833591425300301062681337969703566237066917029656345547920063838217240559526127981034910576506377778345258758569571440402936002095070918976109676777042870485096418364011292543213464914168378594165627571366085229971220481079022616109197526307832668673957780111368329151262584984804274826600051179394295473815802538369654077520689956707627586639067497642333143364550522143360776149342594297269834525150554410718142484365227613464719918294404839213607368509711227111113604616942657815882931625910516305183518328310172838909156929055872781725410764328784098803067481223884863890709267437242426931679722459373027303989275107243858546544430938357867719016043368120284570939179364516853452610782671194490267751101375297817823482180551778846513676944951425)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [51629137924163754798804209861099433461774811941139519527364132,276871612317904150830622245,11107110612476473099508054397128171096414955050,19554590269110882480111983481660975,3464772798805598438656235172195623260157446267841811622954299678435182,3179181154470504221527139690380,92085665541178270853145511465080985011710386808724,232516966545955787595415876555619523630680847483582284993373313318037463410687]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 228177222166954447507582744855986864372235794384123120821439278416990420144701042986176059313554101201648010551403025847609759009655167106150134274691913394552942740031735721506459218312362066135122990120031422333058288369039627639234332266688121291613980565673139893559554612878575174411943099581860506877067456176201168255663652355412621062329431618670954298225230007254987902729808692044367738782792669506796846442674327528348250562908588091166628536633649608761128452320727221288641771363500607745899330405573039428202988038790271229409411847835422000557909100498356511966050012965356864821370052318711190395927325434149107217576987910373814347440106737411568932254021505141440042457158366905859097727989554285907987118031119866392977804658867609306980746822487597378312332896175430988001298036086865802961546933702592598961244031607587488195710363773789485568667147266664055969353718534119527491729603816194773682818912376029428166730231068477760033640756349193349492294278300674873326944142113403155364098316043887219166344956923779306217161518459950475863640392112612477948779176459227621918912725755567768522134262407603818231456001237339099201083887600803790304072319752547080681085109704310704940124732381211829194469575595288719099711025542862999181760547435930555995367448414723023256594507168207238908687544879552483410899435096385450713795551976864986701004655026103153920494901507387783025244035716311993262849128298895691856644982015674300516039825492841827972399464679105221477398103742084433796763036305452990244312168235069767258065226500329702620060562717703367667071436057984688530890149263007335317452607534945520725775070877037070902154715795651580893388778295314479907328946562292835142373264006081472403889393614643269227482120685088383446538732454299457334615853602716899184941593098171322195746006384691361268213303518592749242722770966871573231239204446523691511367701262950286538139137536156152438364879293199783056249939297132558601526772475524777574776223956357002172185047913888329451452136379146750446633468195881982851288909398252782539331850812424092416839710889692338503036454984029667924716399376943011184764281707555549946281851938858896678316587027265890231732543230114518538131369819828080015551668328817771330452354874612924054290710738658217457544359592672957499906787246341345691215080994550287248092882792464323647978675393335992852201747993163360121621310966679061251715180430197064954957971413819523994607330604216711598436063348892279361270972633935912822183101822122231044814249504677376274943796731805497419209479913309124826309458983877041784779017103715885144218944948383519732408205230767733845590928716546404696744376211281379694709431574653792779242999202374209462753687473863621087251029800814781358822185428999882805070590392178636)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [960894954059975403922031350756289174435326825639880738,212694653929521725426691159793784596521,33945342142024709744771,32026880723170248698052,31140950614475461437638,10973240797101630572086985925557503430237104329,92085665541178271583391504706296851950059371407586,6302385010741280337282479369396565459935141261894802549034,34535710009978527066483,25385314061759374731710,299844891680778949317241279,422945898291699028156278707543410798813650479971295801527461915089,169493851927738641124091821819720182228,173989850895807421658861233802314136993492005118154222220580105532183977879783637842435439840477776978358853064017856173892872702,20284618353464552458037493497244159]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 12805696352365372932812781306546574048864784808612211664807168064778501408357988721626286421764427437189458540901389693734123350402513082229913274447724453978012215120378721525726574178956858227587027788697940106083499237375627975469459082233484438182364628595530487977281654352623831783839424301206062105168440140879241291849808880834382788065866764287412827253688393289172628677590555597122981243373287072416394783393460842382089829218788481784399970109665575422582055883566705459027743087149014446869576083072265794299465573982449955714382285521347062394972107539193096298591397722502847219031138786032958694004441431177512856239867199865162817633356348443650671066783749780927274564322291587743744542831648804824680745968241186237282938238603126844608762415879275243291687395286573476260146426079084248210231654578030111910788505325311620316536449034181604332899204551786647174441055692746100244255306600300982425324008689522782614843454422565999362013446539737771422760108877971125333789786610780892976089707700556335668418812714450544292305180501486890246662891029301403301177773920051983054841270636063841585716993899105843957044769261118508207873809913767281935900747928821606045325255877010880172936961286894119957746828626958331411821745283394368468060766852497528652592094795188652625979607880162942706555587716453591840184886351711413925365127203680690764913425731587938736994266799452940188624231468111971954487747733906795724854338501971378376700942030513701363055957344797052491720132708614010275915062731825902607709273772126144288015998192381231786495616790388568403184588387210242563251333158550394511388481033971099496198528209483569386126368361222626036638118563701064105605418035158060315712648177069356143397005790963676281342426405824974378186158450657937600963681121196256100388473758735273621738284907335849424250105064061388899945846230382475165194547419283354240845323149188344014323756281500977228484119061236668080955036208624451466680834383225678811946618081411646968954070633605429414000610232609984122268415254225474227028635791174955727791996237461771428326484116642444578147838099426362021976590890664372699519325948055295159032350713624281501157989493277781724559800356102097868591954104723369198228491479676112114219102598731076550999941921614662465080682042070460604607733388159556218964021126920855770030906441832233527452800770797107098588980846537728226299224499891357876928997281888110913102355386691447463787713439168778044604610024322114795102872737459020984853536192383919852274305797345408032457231851004039142634064222201409042312825559084534101172935229182146492709955680419922113253901733100636130332355448661783528882042590253670244693062380917097339087888754618559290442991514851147453191142986753393133473732955136170691412253651031201502004350727018109594199599092556259124487070546739116831284585537089657505038)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [422945898291684050687276311214931346296868121172593780041414781687,232516966694215747004607739628600817801478729016997747827312289514339651463931,20447125229186972518007435821361940,50624630018985622590793364826525847776850296992127339136461599,3464772798805819118014119860191231514427341159569807884712605098355580,252571494337839955330280902384207965097,680631867726080869210926761216704152120234,28383418767817270214771669894686650233956839804427097401543526376524393406,1047163324561565924914506303759181798635340547629549703686440118643350910110457377101517335491,232516966545959077599409525765045336151396707168833539801687450822504493263813,15603949485625317488184220344870923420542126765583149536378830568137494126304309455825,8578361949337185372363159606896196242680471901159181194224294365696101281824416005558927744740351]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 20847945037385653808453760648381143118682443841053695330316272088193699583517291408565898217053397622733666960976041707905094304045599090637638563544233461966337650653296874646134767194570110699366484343902104649730592214002851741718493161259414109111809062292388468507101058536561491977343287711901371809502555279725883761984929481440480733032835405703333135589163441717203285517164463416598522133036982742730228727410478734621581482274516062931370177248913836350773408034644259939163809007910353829765563424321847814148016385238415879989998296775835459967439982487579491242558584676204897735714840601449981068563202802698728703983316983002271385815264876396097809295857133106179806420266196474242448712382353950331340428597782511389210152307032405465853095622601327411505962141178325508913778621300760753159050675564808983904493588057774916294426759948349571359410764204274896141689726480369646060745675784962228562147776069268937759474980932839952508637455472760095347618117684516705603079163755597469558068701513613255788265280193885961993915878507507453999286481048129786914507892866616360831699679852446256287844941566095985134181260326589343848285824993977348701145665528913560389481340111144842511707933489675211738252477317881299498175205778630179475231596189920688913555065597086705933823130434336169154751333330158439457937543012824718729187609888563163285173112959051043602252443323360865813541336589856677721325039234576565904762605459704028057126938419261159108844783321197446202815602757216928663077638477713677477728039840058819496117835261431000701005414451469844302201292346180842466606640053653125037427702927472812479863114718896982205481930479902260106078522410380946679285452553475150420253954930928450852933075943778035923517116105445863385060061995091259914432322399547138456688257282772281895012379354683048004814066127416299879656120654922348266842306589128756953703743261776300282973572614767713356999936503874808259628189175243158046139990331901702971211147482188672196056195281797532456914184873570516333348613729688626357145542463347577795201089367542677213543309372956671111672133277116502896217097360882675724943782466157225966166945189928491783305565157777347283322246556735109174180839305847492724649568427991185705876925281525645320930767214401396649742396732937089890307692351121590483199070866417277558974099907280529379340762192695635606374370846639426346248309273991134580744833764400872460539921913373387066790220539536716863183369209505672392637338097987088126025939484487155055486251691337553998798817026783536600785882242473455725115253134645953320094453850016584771467617853214821392180687778979929070349878227644665902302190798720462413422475770138575914398884559255737890841799373637270566409606540033925608560551437460679998063513161191307469210524996261)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [422945898291725966554457990745999129132487106499914099676094049385,422945898291684062014137029764802663530042257054103769864238705770,19472975300166533287449279930707053,279289906697023172663290991,86239079205157906778872831968924468295160022510714,232513542497748299734382985861352525757140055143101566235179606149863695395975,2466271567593102496904482958484,1017791214406333026447228085247235521181757004785003672,168162757950270192101414060220384685233,305892915628477941418536118,19960000754931576289883107172822203,3464772801015604143134239033675101187899281601987442768576751931927741,1388518230497209830032462206716756895018174,1388511579651147323549503631893358788291783,769333742247246572737301622665060181128937958792637641,15603719701639831822475596571634924149612561192738196144699885122840597356837018479833,2525623776427347999349089086683,51629088899283916271152125478938625580787221774738716334402781,15603845732293864212733050671132556124021995509049857150590022945489730678626867653875,37634745028553745444128,257528208872237526721670433,2436495720818999346602772639010,6302292200999905342353088488295511259869056412013449620771,422945496140238414564235098243770087669238362195830135022213311780,3464772795389947746495651513741811089514643221993866594997026117561637,769322778442371255615184975570468695422643092731440425,51629088920236003743927949714306651342607855144526165270506796,33832327020621848575053327468768595,3464772795389947749490268457835811963036486010372403592865477922041183,422940675326105637593408521360147742790246908122147967408750374240,422939670205181280796682378510819880679547443102882772190298549601,422939670205163319671685892401561827286586129607179053952482061666,422939670205163319671507437424026623734788572596660615692587806051,28383162620341114032734254690683757386237888420991423612095148801389407588,304677644146900954252750181,304677644146914148392283494,30107896884559181426023,290170534095339431124184424,28383162620341114032734254690416148443855520943292994992823368463317642601,275659882268902548737273194,34535439787401395219819,28383162620341113910113657141419807954598013439979190595529921755794550124,422939670205163318210184206062687318490945520863981625290385173869,422939670205163319671507475550937840831423013033010429243851451758,422939670205163315287002563558229086220368514884161370276053822831,422943086052041860307879600378796497130459709277219982732254162288,422943085733172026078643450119769492489080067336432330339121016177,422941880529638833297706050810521263768542267847729231055081614706,422942282264149896583238048418269471490018715959688782971466067315,422945496140238416756576893335859197836394513302543941249841147252,28383418739834451963824279206724879538165177318298298132999514606835510645,51629088884311197372106357807671425390817081309118601414749558,422945496140238416756755310186483184291557629876712565958471757175,422939670205181279334913077792355887648010027627390783113380408696,422942282264149898776025754966495808161035314756619186581256711545,422939670205181279334645387172236249176693498751434666198835309946,422939670205181279334645436182866295760219106524156689325560343931,422939670205175293023938917915477591997113469800920740809281547644,51629088935201780510196395596712384029622593265802914510581117,422939670523949331300140948532649377484154376684894810826183978366,422939670205163310536230092630174099010865708179080024758399446399,51629088917242848390674260537825504805204907520270815422492032,422939670205163315287002525431317869123734074447811556724790177153,3464762923367724749605429198377346213473579940939873916265950497123714,166172485690399667443894345171471871363,166172891338591740477356867312026037636,28383162620341114008214327863974229380774270330278181070007366594721656197,5284572486431730563065270339562248617437439433114362070633736418798982,5244132566431004603373269816931719171426983716480551211912081003425159,1372184672503439754331684571270876461706632,290175845820747581702450569,209388686248229963884454090176403845701615555870183115948572592494713364567676696266354058,232513542619161859723335694829344311211409958898786581564223175904363056901515,34535601934582582521228,290158726161244713024531853,671993695559611855983024589533575388228435957975562081447525812674240157165748497781601904149490802240910,232513542619161863741514614767061149153457248658094879944964455610928793038223,1904750941136173954853566330819022587831380054127327196986312988444161000956931472,35422018535405177449873,28383391779887784862224341847418208763412254874886692398258090871643614610,5284572486431730563065270339611255925955575861726048667384572132896147,422945496140238416025826042003300514324459604460440117972126576020,3464764567867161143460057682989899176283961096693075424966161178996117,3464771149885390413316256481211907536116565500614637198443808281243030,28383391779893007459911035490600105635887139983915699592371046745405042071,28383000808003157317623717294058854718316317902062484679239163540208004504,673062992322083862465812984350818381106136534134027426557210570137,3464748112821587916431666311643351733209495742312518328325721400716698,1904774464938506712500227377895554477598738603101740642306848585815230131941059995,28383270460127782610776500418361662710428082093666463134783258710328126876,34978161645170424458653,3464749760938204302039948295672311135873910842585907515719023961484702,165507384894864844945265943636241460639,290158726161244713024531872,51629064439221659510992333107718435747113468429779707104767394,20447125229186971148844974011100579,2069076316737625408024875118060076304084388,21251820216580740263333,10973240797101630572086985925539460442811182502,27451890063097732705703,28383000808003960860259518682127565943925205965893609490338994575324917160,3464730012271457398131710837693305941496701237997632509806080944942505,769322778442371255615184975587394690023026612446866861,36602159508052907961775,159159039593216606432268549924274373923725361550481224900124260399206603115420432445910468,15603942084883703676136608919694043120135179449390183622869808439635249975207247392255]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 7309125907129169928368125655494148907409339212109289629407795387415089669670641170648737198814136435990714965827371134135874417368945093763978731756288370311296861463083046981151869815438086774128303744973024372405823124623579302757766941293912496958753561622665370301666836267403523364617823262973765912355312743114717507017796434432611167073402237921421500714262287457749826678396158934424950041491963256130088182885751797200169904924380196619926971063052983464372130629412187098902884931650946475269369445744577568689489714760770342335369073779071287194021326223750212595699607156178649650536286054396810087116477079218037740609675972769346816539679403212901379657040019516370421565902064105810950860854383342913901333273453565700328729818557793870205056903196055528171238911247207663527291323165172068726705121905887426022926142613656837131722186171511249509449917973234531681060758167694135127196431509337344219617073515768809349545969396562863811659581789631540196150567975736775788089224463330627747484353192602534733289511669888120848814931207643510413043703229909361942047208014244506777155128799419325365405737928087137304192573756884576958876803003581476275677807362515716289441011068613313500836009046907018614937617114249019144219310664393751455916772232707774431938442160739655364012993905027441014489928162907206335661861627217069027007441466465198681720155531960765856680087543772134817961882032594497195763384848978268425572897718915409282303788598669571997393498483277198574463429008452562117964342044450657318171062834354627240866932897676143670113353477881969442658629479550413463547981531513492357479330586883043631938749136346376266099656916453037702913883955681969842546922667459202857348070818375960845689484920395783394637936133064734170542176015070530242503709268516755077559373700384400108354815711434254456331002883741568061276111002464499820055743658959639923873852965358901514337326299100426654922069813584873322833900997185075318900156022752264863789270700975719710482362049172231949685728836053612805845403010742769365816607498771738978804394024741503240560050201862505909659147420359156175508789459496770117547462356658117919907947198075119983303331472306249478642251439790918096244283817936854156415278214542147769729173109034083299462534925101522824003519887071404295303591911061811535999891195718160948990135572611518165864339139634498425055670754559662908829219369016422509742313081432756761388376824060437706980168693076907426510293651681588561363846065742029032707605198225384002690140213386168692674341247048560491313067418304372935255255342492068750259538275736784394101947352991815928361147155903957406919115787145981480880043838038272036883631124921214266219798229214036992696171390051815432204354100628157133349348775912376214662008875702730920372485706686907993168769698138930989602057038989087701145127188985699722412365715640313569960090342506274719974686563779344172268653153041456922578332715843507962162214956162707698058234201515527775555994452260980247658660144726703177274119874466325595165141283967383844191758463115018329739917599608002515067203924595852661867001986041801630962107828161108306922944300247915006355102498135233869831612228330747870280072254222172788678635332)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [92816639394523616967469352940122129015536892063468,25962752094399687247816815367073528,51629113404235100944582463499637650184883261410059124911025956,645089414847623359749178508247344801933273926212031556310965071653,671417487764762656423658015168262734571170275449306244594034192166,651671433076908183917798384977574528511377445061703286233850883879,646734919404944565791333477429902476996429237464802546643805056808,646734919404944565791333477438542945905338555046229591152716066601,28383000808003156704508751810222694239674067228575156517363136872909287210,1531978879875396116377287794768257073182733900115190496003921137505544333997342832480228388652,232513542619161859723335733742556468241135260513530316140468723396675212586797,645089414847623359749178508253327139398874004639768052565390831406,232513542619161859723335733745844980740497328054852856142006710342211995479856,15603719709787537038163706592370099032284055145076540147972517867856243109886543146802,3464767858876275770904171769696778689098054485285838784208396404830005,34535439787402737397558,3464772795389947746496016978386793712867118337754359135493567338688499,15603927259875459524224940760372178412210793097247825212313268181395625187283743715327]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 466933938439770871992374609020976551010165051096988556758745593129315786439616466278010301181499361160840677958569936439784834089287296228262678486676163758948527774252649477546423597419955625138764486514453305677375501103034947474136482490196068872711455683108881273682313552617920080750015052389888857113104652174186316275145810292281784414953015004098486332406998495938690459552102378165754339121600146881521491754961638243898948933847468339203489270463667546350997672382791229684333895730080834345982721520659413703533968864151823976587066640580116140006404289565805048215797363641213160364560081668366554884907796459569843355665270738705123096140656893871821559722217039194029915040919757137467831244604835028794736352507763292195151756787878667014142970472191007317697956584447331520362546845525542380138028971010871980546285557166943360337956713287918604033587685194534450554381392852111405194613568756598856370247885551821355518936942878562480273038899972895674922847709809130633292981095047431333658919408179448331338514151029168604560455798514214708634396646811528861640875284021248363668025838428375848284743783129496916356409288338875427284220762191022706193207963895697305317579651540299589343448993464587222285312669521989710552732130693101833307229588559105562777277940826143335315093795807881463758371771457958984645512194648947943307849789619024831001118301279906479003284099096122525684305922013042416773448859928315677291689727545622183412890366169194793366079529267187163161458149141857793268359818976313732852501108350836134525202559608637060586201891735527713815072322038749006099275227236370844516967487703455649272821641158131627092945381712841597112726872632964004347422246698643281315233783849929838282964265668514173825147079900686576039470484184431100269993776810708175119231511745790806041752852901532476657603894025111116789119962701714522846966536355089846854410566766315154994737407675380890244025365583345769078073467190070323019380647002837428101545576274740546111865106422602686362338145701017690928593347051728482417465326472137952558858619850068770943814039305279588281597199866437463326554231378542597984753682523843040020191405351662522838897385942781535096620845670799364995412644037074725951670562328863274241343311282775128965385004550198528680185159507499060033880920564563724050294524946586359527635997284703438288930239218432912817958880500009766127478997069929981880978275786536490428988393041741819847750613423092550418533879397561139830929219114189145852496979338451212713255167214911147977824369952191256032990264358952025816503573975348805339504771537090924813309808899156888155789964913102086104800070883916694709271883815103214813505161756801901265572485951180446963150134262804269744349514795203914595988567737061916418038701397904027049698877227805909697196352820516062790249110965752937018296424)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [152215023827184312238058231641702215805,9817686620994548998988218738978990,30830530399284500837718460707811558,51628377710592687136765736211105556826157534486132669165777312,51629113404235100944582463497447011241583934394015750590050721,232516635032932095435104058934581697363525994454423828801640890307520016331216,748378731548155945006366071413098207939578939913449941,51628377770457621078750048487749649231358392843159380373189103,28383337859998467955095257296919061324850302795537333827095034481662145015,232516966316756741382263941512923728967617115807503167068671854111498982830584,28383000840915056416521078219408540535308726672236947513922806150192738815]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1810180567641219091025194617678058888569184180502406773933145209099267508475889739309836624214167287785218711367834360050532134614652748620612188917111818534750456020725983789748791624979793924593633078283820135236572620823370326846110537260973502585738019445298065832617076168849079127882084956533891424812895981948021262072778388104908701989448729115405207442452220075742176887998419369749000915169855432566413834265585817620844893569823890327427378448700408694408316760676119593081635618682937920803783374372776085149179944111220605666602212302751656015121016350851727277036346138840276398856823217163945889888563370914734316296836429944024470373388324321372766584472705063712721983679319376241985998465493610711492121021046570204944064563851061778636291027631005696777888618133239145941820672450638315531048622007451786129881700351539115519914973148595784385394194028432801166144419245963267392532514875196976549877480383369333589018877051773294247944491235406195995240333947832980790157839331442166625802076149512233322937362966785452489154510157355455765229223165723241517213908158084339507365157376787888192933626664984073514857015454766026987620553754077303579661414682021758658504912487454539745895959372352173309213369820465839295580496781721534318282089356727939274485078271191593099899037944794501954921230756622321294513259189514018771235098280877583921548033645191361219899727377676449962696481794940663495453392877664261109583902811107187475017334560647483413820854997343782731555506220461301663451483781367242303306021104642715139044790986816921893528636816667998619874600866552832226589382931843064726240244005672403474715092891929483668512400686432668440322674222858691332102853227870705547420615427319555767543884283982981999957815555016004108613098075913854813656418138174505752708793801426358069544913653615094079704109612896940319530847856645859852142865443339684378128069783035137442807754966601498782861762865890934202323766105240590656791439709623761522344947633447668713002824138234191680822532782809100383169778051044932589582416223059033856977286800607416022550166642691288884559902819258753123339127513056782849191471712041491850005195351771348172309126252845214674043266823164622898698059407712906024976415008782813729595803240016615006070965753526931044154612858123713508275284681813392059116171422012104353415203576045235678803180067014088069778870033810835995755516474159855404698202244911212853566392871543526796030424036931421934130564708814229759977689827855061105005377087931521475419359556844655646657058671839802196469199612753571785995883183294022729183386246421693713208131245091416257963022269040502363803008381971532591995826645320026434694290030531179956671528107851785256242252041363216280920976447850788481104206714477612831438160285864958608354607150646988968850442564855249247166941017618)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [3464721782338263710746506106613041604244898047723285448378617430979126,2505880815361123995161929888315,51629113404235100944446330612096439847944714442836293473710735,35130401235250242279440972948353680,33059411797997385593489,232514426474068210756607596471845641668901438927476160184831614467778768974483,2436561008569273250905637696150,36749337333016076432034,36749301304219056386723,307100217071630416101814948,37339579102378276827813,304675871025422751275332262,302267762221753456221336232,6302292200999905342353088488295511260311886373765721797289,301053965723062451301036714,308303683645916501410689707,284125610047548080298373804,28383378342703997578472694878839678298714899219187656151727138025608491695,252573928345834637449756245240507708080,1339506933239945138193621799231560516809393,214866466393262422863882389730799869159481864999467743933378158201931137590045035973096116,232516966397656327438428247271437187295268146567432850194629463643256129499833,2525627403056926584289688892097,1904761801283066279231364081618768755046163984245488728043006696501161482129421010,2545505767209436599871960789739,680645160330626596670577655255639759172346,51628377710591224698360985381203721887535566673464294751777600,46773628239752292383868226116718351374027879920451,28383418739834451939295371086097169438064004476071119723802905680146248523,51628377710592321761220268602775391804231839112510745734984529,18600585601120942587113599606697196462533653338,36602375933722696135517,232514868253286934594888705143325956830920413980159534356853481487529025647457,51628524925955447460551418251869948726128770818279277245412196,304684728399037254392525669,422940675326105637593408521360149365521721305202392133659744187239,6302361055265801680875157687708626019909003730027063194476,51629113491048298603462399448038576925718339468977199716938605,6302382007352917595757608717178029622892805147462160102254,2387028900330870629520073470834,51628623005671524557481645677242875163034984881789644976337779,28383391779887784813184484539352877143536943764564289806116868690331743095,422939670205163319671507437432666605707390525770535361584410047354,422940876193424036460970328231909502434400995215066257912115409792,51628377710591224564556518177217053856476289048563501343978370,232516966707695714110636073008101396725935366993670568280266959660794535392138,25962128094038380723412692691301261,3464738240799365009346336443558950513141643211268280310416428080477073,51629088884315947252427683242155587366523409228932483195515796,422944692818431650387718136746737593421130277247955643506107528086,1904778990827947256030222101446864150642090364769254164488361869180334129235800988,232513542834856248026027104036995382909834619927396392287585520668797744100308,6302292200999905326016876420098895181881267634567723627477,1531978879875396116377287794768257073182715938990640068354776581286284562315227968153085457367,534840609507102554924795573016002642657603198601719115936099644376,28383230020207781786728111778199257406538797154738291229760805450860639195,232516303816527066429039770552539597776363597448118729797128112700441622393825,15603845731389569866843693686959393758370866316164483232459938428781821377864207873002,232515751838598752456189297021342424326710610106047254239421677432953545602030,5709557067813683793562351248828859055162471409,422944692818431650386781456429793649302035430250314459467433817074,256942080996136223652366483525473862347660494460341868486221126403668494922742,40195220295352101904415336723050225075336245720057,138255939232536870584416698647663916027,127827189958060104433582897079366963593351056209832545671266963534785284411312448599929855]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 22734890471300892552022227369158397093763532084501339471865090268386542777325165438962046337931427209449154593169566988136695729819158636984446311314673734199234974470714363407889808745261389340320348660332936703090516728112755220636671454101454450817400978318412382609999056768189299341004070096032525721345253388643893713363466567141950246246603562897807246312020284751610245619058733893721592869634706761890275024254578354469547005939549915587032660500995753484184420316321975630378148178860081324015141651885518127679867102707801536753096366833728057717177503951551807079787090757146412832574231020355125435084242130210574324356145894145067400756242502629684438636608229991106453125024750090642975421148849914987798517994355879155606067714140276112349425246143976298563806532934206862801949138038655674561139478911655954036040694564053658261460927388735813346763153837442772590198892726355484612932415586187868993685898748198998220254916820069273833626157625756515202215859990726712933130090060643493050771470097073938240517136510610954114229873493948073916581249350663547404627288082717642749271291016354657509304404951540890547997736948209197473635275377005221725452188016870413729564462362626730828087580147629103105744733146934869222999255410929026723185537360335312766910234822623146223647886009638960121350538621550214852298677308313231155445865723413345146064276200820345421376992123814008889808699616321743111496937814535875752871655827953428283074109697947438453748920549749742906847016819753758064159880191264466397155350240000017575475940748663999407543348016495559608935922390642381894801109575163093259213708261157823302362104745263526056146647227708591215450748649959600976748792087447893375033096054570850754199976835447439496186910391894474401726639568487942045830704798717273198635966435314518804547930252735216768888141888197102422728579269390685076967222116484875681013895318547358394102521721543461918417049333012589337651686661706470970301487796996481238278521952737696211703979347086809628748360173187102390485533413226501567439501218086715420425187057470957340921323033661593291074106659891038253032996759016509127886134231941736792001972751702725241249942176331440866552765916915289198022247685816113243914222685174218515006319399723517536932720519080810402455283950511673103421218267971177514405568380414433759944627268158020135272321609105300790531777014995858071861278702638678192172494485422570145772836679481562317024260369627659906691591875988541057570535906438033807328595999479261644413444781094154576784990209916007669893050628016288171718994188393605788840950619344450183856877769008112397033627879984395965748916940494353988373891211920209077558051280193946170234762047728481937423472427659521076922200889945176086416195867247842360580641013785040311468789969539248825733301686105994930911238067195261524309308530877301063374962236698522597405235333430346044776987941368901094971851140046927098690927790199122910828728197204856317705827473593497145234764851636716551032780094709752567303782200153287861051269611539995488045574777204939290537012757496614535383725098010175226005921953015206319008519986485838037584812412851752416376687284812625432013325525486090164612134159517277019281121989892583141799615007581)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [232516303978299913683063003988872785747650941732464087818897671194040517702658,2218658171998576493753647576068,422943086052041860309039288147727938119913212784603687160017499144,32470161148235592414218,422945094405805179529225189853438353217129524920219961769113596939,28383337868228401663701145327823143208422255262597271221976045975638029327,232515751609401351747619206104306721184527108396395412257147872816832363541520,297423793991242603572081683,28383162633512583462580806353935279074481518730283192686604383859392820246,422939670720108760531242391242573976617361086499008202774653350936,15416493386689754228425211498804249,769328625876217290540666257461731687210213082588427746,51629113404235100944446330611853100464809575648335472519722468,51629113404235100944582465493723032777500890810857082346976744,19489302076080480916615706220913312963650619842131735717535038705984324540661352019439,2905332102430924135113762316181168489806165441168782934479725872523493609178969585,10680982342431120771172932844405152239741441790288282869824752502970144746392285124574767934649855]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1765651296689376232467606262360115495779431129309319861752725310776746976976455318501498297658525677087324505129092077806049628614418127516489271267715149952274004403491499875759438476128948869425584428697953889062488764136993078460255661473857504748837150881081823634386411438775030786357229653665323608846742600722023088905077290672331003621126436468108876953076057465713624401584367479133901304407780294067524105053299828329462074299567819740114871769749389292965008572031331173722888382521019038146618425341511143453414892717817943023587282241635775816233856827875299704093437498558468605958861384436678916092673993513691337651415706676056379589953830636255227952010365905805791413558889599931946979547316001323407696368131894512563743562582207025505343896687926496830695986692081092907939083380649473771000876001580473195380539649823893632958229578919865770998218473399953097315978660812293905634410110824309086595343163636769358433866070440784616520460741084074203675966478926039328038470201444507721889904854268047948191986244171409745337222296653905484487512347372052188603670127219983845519573921982753077873724970394332872142008953620416276295716868341739209182867066852476126935658097717612864664959352133622364020608313005917084261018623987064058616762806535703334507059917278195046131857112670675944500830999952017129265550394442300769170450500675694839225462268078649794017295698969592502605991695743675057882588783241557792533371076695432229705683299555834750725579974611103780508728930302638407672464724592348170215428710922719848976699896401327502121095130511082704137366823012081670869010845463271953298725106182373932954843315722813505516872016791634223177901400310722891255859508989465491387326474858292867856962302306573828762936429377547111449743330672455928886331871866839902337421083766417772471171025414930158232560132610268226798309119265826063624695575766686084551219214587650951644534858092961341157927893720631427000910684347801095666030001126559119109873182936454037385420532387767620223155083871462220286061077725531098456588622565599363935586788693807343629091690647680104744184156699053898557925009089110548505072821752114960459879895238259752817554945223632975200934901181788550502919594751780107029569141388018794519368525866720955494716944465943026723286000126066338408200569609005928248655335852192864578142324493102477658327156494396761715918883165416960344111852524575311835010862406464401538952212207222995800598415956096224761403003195968853025399534292176063866007493568048628284741713788320789918928518204958306240207684167463806438789244271746535419705827166104573224949013991558105588085410702128629972844992388707535351439947026557938921596619986253480694804778931140373631790247056788052696428193061997029908619584238901861885922337002280486526708722591597520371234891562414693784628601567866958212975870937390536733899687926172306073211388912)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [6302382007352917595757608717178029623335635115814723434005,51629113488055143250208726889341405515993513391150112325940885,16876945707096785960011804034152086,25962128094038380723412692422669975,6302385009644083379476242245564749162443853767027712767644,51628377710591224519955010500110732731083898072079205950994137,11240621053782447811093171328805146005700261594,10385831779224763902526348621035228,6302337113312424771125806874405411384416733602806414358237,6302337110023377064775319389752874439256917357735386724062,6302337114773926408456709792609096217133016622462346901215,51628377710591225367454126715095033721994274589871044199102177,51629137969076798068931856007688487049932670250732944339416803,51629137969075336567294525104770283365099953967713288406873828,6302379014197564342068432236031492219945180898712603244261,6302385011105585016807145163768433995160136786683645310694,6302379023333376872097889283271674356548605256328016738023,6302337110022618790433920827963568738490992422088719906536,28383418782628418389481934908889817573896638195599234513832139668818147050,6302385011105585016807145163768433995160136786683645310700,51629137939141223979617388964538405407250184811785714205112046,51629137924163754977221060485085888624891386109764228157978352,51629137966079622158900591552868724243876713430083862837245681,6302385009644083379476242245564749162443853767027712767731,3464721778320697914753008636824903105226158329042039512354671479928564,28383108700447779633374948182984393879197456914377881617076962818513614585,6302385000508270849448781474346102942796846244143765043007,6302379014197564358419932860207493373618424574892307298129,299841053190673176907265957,15603949474768262699635125030517914526404285747960927119787737442458093686101191342079]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 246004904772345883701202035739044212997898700570286528579701642977158680922811922441644791247240716613095075025777705121604890775314306080798825142673089269749977516066880443755662427447018178959096579140119994288749944915534110922081397607856115170117545203187554974216419226505359690175920006692944815218396681317689353298719832587232899584245454649430402146040305408299034750715018788943186197131302994784789124515206739580011541878491525616323067634902587794845932489426043510538953448131665271842487809413560331263319208886991504515148992312826242071355751617958364129978933619078703378128430532972768501832477018766001026556288393309257423176277204013786007276643655633977221691636472184703776761061559720774700209335850774640386131147666752152269981062987247849157390291645716291100216274497178419594371392429257513789093078673154003645377835362343953649753731749830555337597430520853541830927026858008286279112404265132607823031049498959258926144803428793588724719330666226299172503945900903745223945123720947139335757850464637250475071757326253463213083859936317691641033549498978688923822603860980941646743662198345014748775969374112097851155591338093700565070516622313209728267840885762351744726383718521112406296747997986288533822903424037203423491084235107612477140869854673392396195951700534985303216095971512380668147052917247624997576830025321660026489903923653429486139462252904597370774086533914521211699686972461563719609261778486338672118297147836419055209641920274802897193831937298257307372595530688407250359940089881551674778630286962752801448460900380387786926849026874079870116174789787271754893770685736631261974876813015748352995923895840469239263102919435147138383648066524024082628413717918520583662316494686162036606739603977528027226692654568734603281490794111137351925720234320856048037548903823185136933356779853100753276365201778730016453216228791706861384543311276474786010079089219326296815390101416930532258563960649691634821049365077879426897334867212579043800311624583775033389282631067769454143149340081790413311973196017308792602130652541172457495650373541942833837028534090764228686318587608746410203018754477394589635039570140631117548585065735535245882152010828510847393879673781259622881647777448597961425522999688119579720229981715054846057643651137325362880174058920428763937005976501225150815995183646218257779522430597332069052656675416014889270926862686314304333802869461764707589221497678965429854631902700836622911800384317683731742515474090763525336033838838176277304487947085546280103755212999676209581429849940098851144054648484958633969607869295316710331004785245655081603909629225780891748870454784897044570665667205148831307353116323841307633580366031450346027477194384959878564306821342911319192406651578779628279104175165101098757877811652359442539455402445193457897802511470488554464115311785320204439085007307375104989556513494095071276383536127137778145602396778887383853210024014173029301590344303505961074446945201609576016349441559234525)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [769322778442387607115809151571622368666325872727210011,51629064364377793236013772119315237077135536738828950281566236,1904772656349720481811006976260938955129308383037660914482177939635593656776177706,769333741131947948700879970358646194200781878352328748,422945897874749480773394954716412953379375815456352197686718281828,2416723743319369188481472018535,51629137945127534686124767317500698482056080060296413901142120,51629137924170697333027617647648510744529118770695083184273788,70273707412418270082121792056014438153793916956150501382500007448350758889952265883161609028470913412,28383418749713907697521528593578116215076002717500658912528437895255472609,28383418749713907648421806351793742366794560718517128033997775886347057661,28383000840915056318435378025374036830617189041646365561403315025135581695]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 374794660073841784259064198670847634486579005443643103478265873698003259975666667938073467378320891868119164400990651708826225657896388765849423771159287062128242892153380206931953385733298773415099376479492063728763207209374944842801084403861153191174495265670309561472675773329869967975250214942643827646999921315773798237006601884966118838182557501096491770535986361176353032715460664327122719653232714381177339242918082104908830102390280913656596783455450699350103936016516034480351781713610534234897686641906130331618257702982235733581411008353639125061905976895266263001233740452779640152120400973637512498203373457975023340003507693080294751226564562681697089845161806154519162586660847949435048647022240794348367957990745782673947651990909924737217061800069664700337159395832366019089568084155100530615163642542968342882207318592763036599678925253871839094364913025217442935731838320873743051143404775502201741122142405988293521416402131243280376629588349407562729373805367962903038443799550889746675979203359175295803343982092999543878910349540522006279740978581229309809377112546571916455695960898902947708654519729148862573941990697866942422280328051657689184431287691861433805154045153956733620443537413487444552799342278444050352298929369054175595441990530355780172411001708642411504930403511388954634560505574648770607829355818207513436704406202557835158681519284438621280581388344898840011546289870562080418874899171443613588712628729414509278665976842465142767642658274823618057020938188543447312997400338700726159245778361004239912147658338419625258832536422337862050187115730174058846185079950237490997577235912097562411330366809152364135005881777420920855553262521604227728395568507503472548609203247339849532735201421462976490381031121786556527391459116694836773492885270570888605953313904876898375524295344628561717212622416789449137194400247671408105564607858068336567808352410416796488561625766100446602677649189529917636055664418123873751919433497941071821999925969330694599029574965385645484185917167947576930829450839527041857971763993988662558055842167447598556939311113824408074222128549921356790684291207743614914739158827989174763394863080995782465974799102843006054894886215825194280364147142654631506865075022891002040793642331011765898183943042694489591810782240117291156728131629483115372584883720524198287265895010717669092309485911751052312685665005915018239469884259814458054829627597174490361304679003699619258898090413636013245348138516592798104790103073512255212645714267689741354513356172007484783446160002814418933601046523140986676346577084011785571176912506422645670577879720235133797851465008333283906710533275563476845888485381256028276091378323753259150858626721916682517494809071286822241345477510365725514875244481805498465955079034702647077557100073793750949328471638972051982686352)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [93911471977828522413963009713191979421709361920963]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 452 s21 14848 (Replay.Compact.unpack 452 14848 1247933241204699009540222279594852709534869768784586706071023252620154691835910772843760705861938040824682300621917907808503088987023322717332550181787891777023381331939248606778491038294302784050511216196905789652199703448487920035292141064721270507470880918756057624210213636288457996071856117568356467594254741363325694194044698068250703160024402627330262842689917730020013699970698853355987190612151017606969251951742773273423498226740700589300013862524367566102486896842218821522468931675812415359639880748973955458888602305794010741020731857047701349721704015501032990834814983667909981258285031219160699478897910460416673775305317221271219947215181516200990752833769956190444254362030794908946609086749247693346856789376540619673841703007341708680208949509915570823556834900523676020022381095107983190674321579100515294225604887191489351855768322293356443804892562117087933621076867975348549324096581031848096551195816880528723433598067786969159919942367052332381334646154625235032193549518729252392130323718339176138277949928075095158633946820098068162784227176983680220892352256125926318017038274165625370929845920495955598055274224548591082626356552955673700348250660253693540130466185769873918289586282352192878789227957132583515161060791711787679429333859768716296780634908905074356649349125523478358522404301387224058682506464280987314826364783134494716091454451408459891741515213739266512879838648498993885978455185601101092717334318551408782503086777503275032749977942834581405091471380079258524175590880305274790539483598140987947638620593586130146036100495777064822535848047380121515981065820183436399923919979269244212831540043159541154586021536006115724918773393951248836528727064135244243093182748066103651277130825372131240415616551563501461829788366684996520955570751772252072825380507425329046857366453080151242733354179302012965513712250654090427584001950671388046605359338142400814867235813403801162994524865147121022965393775511476309110210114508330814052798525321270616062701102702342250632902426514272072068650392456065167164630879384855761654942778057917307259965378846480665631968673513679663718795200325956947571191787261991309927635622145020192710797882637808459595117445220359836781604532260102352054741109967680410156721330894423335013624921563739811439026179263645947002037360400599653262001939756322617398163908088097742051019437556887218085302408323895267916649157771198785042)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337520581971511847782520680513420757964843802471949776898228224 := by
  have h := step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))) 15299
  rw [show get s22 15299 = 231584178501592337520581971511847782520680513420757964843802471949776898228224 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have bit3 : assign z 56 = false := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 26 = false := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 20 = true := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 63 = false := by
    have eq : assign z 63 = true ↔ Seen z 62 0 := cell (x:=62) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 29 = false := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178501592337520581971511847782520680513420757964843802471949776898228224 : Nat).testBit i → i=29 ∨ i=41 ∨ i=52 ∨ i=58 ∨ i=65 ∨ i=112 ∨ i=126 ∨ i=156 ∨ i=183 ∨ i=192 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337520581971511847782520680513420757964843802471949776898228224 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337520581971511847782520680513420757964843802471949776898228224 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337520581971511847782520680513420757964843802471949776898228224 : Nat).testBit i.val → i.val=29 ∨ i.val=41 ∨ i.val=52 ∨ i.val=58 ∨ i.val=65 ∨ i.val=112 ∨ i.val=126 ∨ i.val=156 ∨ i.val=183 ∨ i.val=192 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
