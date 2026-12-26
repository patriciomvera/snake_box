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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675))))) (.fork (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 10939850883) (leaf 9866141827))) (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (.fork (leaf 1089541) (leaf 7147429601283)))))) (.fork (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 11545744547843) (leaf 20342374440963))) (.fork (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))))) (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 7231862348606289805445) (.fork (leaf 39033266823171) (leaf 39033669476355)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (.fork (leaf 22541666164741) (leaf 22541666230281))))) (.fork (.fork (.fork (leaf 40134926082057) (leaf 84122371432581)) (.fork (leaf 110510650499205) (leaf 110511187370117))) (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 6198790635083801870468)))))) (.fork (.fork (.fork (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932)) (.fork (leaf 41232558546947) (leaf 41232692764675))) (.fork (.fork (leaf 41233498071043) (leaf 41234571812867)) (.fork (leaf 111609893707907) (.fork (leaf 111610027925635) (leaf 111610833232003))))) (.fork (.fork (.fork (leaf 111611906973827) (leaf 1155085)) (.fork (leaf 24740957921293) (leaf 24740957888517))) (.fork (.fork (leaf 42334217805837) (leaf 95117487743109)) (.fork (leaf 112709673787525) (.fork (leaf 112711552868493) (leaf 112711552835717)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7526974222789667537028) (leaf 7527046286980775231620)) (.fork (leaf 1171471) (leaf 25840603766799))) (.fork (.fork (leaf 81605370651179753903570950) (leaf 96217938927759)) (.fork (leaf 7600770206283894702214) (.fork (leaf 7600842271574514024582) (leaf 1187857))))) (.fork (.fork (.fork (leaf 97316511015053) (leaf 97316511015049)) (.fork (leaf 114908697059465) (leaf 114909770817679))) (.fork (.fork (leaf 114908697043081) (leaf 97317584773261)) (.fork (leaf 6493974569610265067656) (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)))))) (.fork (.fork (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 1204243) (leaf 12645793161219))) (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 98416291111043) (.fork (leaf 116008477155459) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 116008611373187) (leaf 98416693764227)) (.fork (leaf 116008879808643) (leaf 7748434236364146507923))) (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 46731190542357) (.fork (leaf 46730922074117) (leaf 46731190509573)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 99516071190675) (leaf 117108257235091)) (.fork (leaf 117110136283283) (leaf 99516071190661))) (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117110136283269) (.fork (leaf 7822122132367603810436) (leaf 7822230220957683957892))))) (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140563)) (.fork (leaf 47830836387863) (leaf 84023517546404981246148614))) (.fork (.fork (leaf 87421443301523) (leaf 100615582834835)) (.fork (leaf 100615985504407) (.fork (leaf 118209782161559) (leaf 100615985488019)))))) (.fork (.fork (.fork (.fork (leaf 118209782145171) (leaf 118209782210711)) (.fork (leaf 7895918115861830975622) (leaf 1253401))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 101715631349911))))) (.fork (.fork (.fork (leaf 119307817394327) (leaf 101715094462601)) (.fork (leaf 119309428007063) (leaf 101715094446217))) (.fork (.fork (leaf 119309428072601) (leaf 6789122479188201341064)) (.fork (leaf 7969714099905612644488) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (leaf 32437673631771))) (.fork (.fork (leaf 32437539397651) (leaf 50031738724379)) (.fork (leaf 32437673615379) (.fork (leaf 50031738740763) (leaf 102815008776339))))) (.fork (.fork (.fork (leaf 120407194820755) (leaf 120409073901723)) (.fork (leaf 120409073868947) (leaf 6862900449933387776138))) (.fork (.fork (leaf 8043492070650799079562) (leaf 8043618172539944263818)) (.fork (leaf 8043618171440365453450) (.fork (leaf 8043618172539877081226) (leaf 51129237069845)))))) (.fork (.fork (.fork (.fork (leaf 51129237069837) (leaf 85835946946058649289785356)) (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076))) (.fork (.fork (leaf 85837127663781805736230924) (leaf 1302559)) (.fork (leaf 17044242358287) (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358))))) (.fork (.fork (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)) (.fork (leaf 88521357615255) (leaf 105014166282395))) (.fork (.fork (leaf 122606352326811) (leaf 122606352326807)) (.fork (leaf 122608365609119) (.fork (leaf 87421577519247) (leaf 122606218076311)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 105014031999119) (leaf 122606218043535))) (.fork (.fork (leaf 122608365592727) (leaf 122608365592719)) (.fork (leaf 8191075032088930599054) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))))) (.fork (.fork (.fork (leaf 8191210140077751713934) (leaf 1318945)) (.fork (leaf 18144022470681) (leaf 18144022470673))) (.fork (.fork (leaf 35736342749213) (leaf 53328528793629)) (.fork (leaf 35736342749209) (.fork (leaf 53328528793625) (leaf 35736342749201)))))) (.fork (.fork (.fork (.fork (leaf 53330676293663) (leaf 18143888220177)) (.fork (leaf 35736342732825) (leaf 53328528777241))) (.fork (.fork (leaf 35736342732817) (leaf 53330676293661)) (.fork (leaf 35736342700049) (.fork (leaf 53330676293657) (leaf 53330676293649))))) (.fork (.fork (.fork (leaf 88521357598865) (leaf 8265006124671624773784)) (.fork (leaf 8265006124671624773776) (leaf 1335331))) (.fork (.fork (leaf 23642117529603) (leaf 91820295217283)) (.fork (leaf 94019318472835) (.fork (leaf 98417364983939) (leaf 124805644050563)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 94019452690563) (leaf 98417499201667)) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 24741763391523) (.fork (leaf 24741763391493) (leaf 55528357437477))))) (.fork (.fork (.fork (leaf 88255274414894044026257412) (leaf 99517145063587)) (.fork (leaf 125905424130211) (leaf 99517413499043))) (.fork (.fork (leaf 125905692565667) (leaf 125906229436579)) (.fork (leaf 99517413531813) (.fork (leaf 125905692598437) (leaf 99517145063557)))))) (.fork (.fork (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 99517413499013) (leaf 125906229502117))) (.fork (.fork (leaf 125905692565637) (leaf 125906229436549)) (.fork (leaf 6641602578041397330052) (.fork (leaf 8412526040113757855906) (leaf 8412490009117514285188))))) (.fork (.fork (.fork (leaf 8412526037914533249156) (leaf 8412526040113757855876)) (.fork (leaf 1368103) (leaf 25841275035683))) (.fork (.fork (leaf 88859811120685952352403462) (leaf 96218610196643)) (.fork (leaf 100616656707747) (.fork (leaf 100617059377319) (leaf 127005338443943)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 127005875314855) (leaf 100617059360931)) (.fork (leaf 127005875298467) (leaf 127005875364007))) (.fork (.fork (leaf 8486285992611741450374) (leaf 1384489)) (.fork (leaf 57727112241189) (.fork (leaf 26940786647049) (leaf 57727649128457))))) (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280))) (.fork (.fork (leaf 89464347826477860678565896) (leaf 97318121824421)) (.fork (leaf 101716168335525) (.fork (leaf 92919941079177) (leaf 101716705222823)))))) (.fork (.fork (.fork (.fork (leaf 128105521160359) (leaf 8560118009301034123428)) (.fork (leaf 8560081976655523119240) (leaf 8560118009301034123400))) (.fork (.fork (leaf 8560118009301034107016) (leaf 1400875)) (.fork (leaf 32438747504683) (.fork (leaf 32438613270563) (leaf 58826892337187))))) (.fork (.fork (.fork (leaf 58827831877675) (leaf 58827831894059)) (.fork (leaf 58827831861283) (leaf 90068884478223274941366282))) (.fork (.fork (leaf 96218878664867) (leaf 102816082665643)) (.fork (leaf 129204361732267) (.fork (leaf 102815948431523) (leaf 129205167038635)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102816082649251) (leaf 129204361715875)) (.fork (leaf 129205167055019) (leaf 129205167022243))) (.fork (.fork (leaf 6862972516324592599178) (leaf 8633859947400709554314)) (.fork (leaf 8633913990596238000266) (.fork (leaf 8633913991695749628042) (leaf 1417261))))) (.fork (.fork (.fork (leaf 59926403964965) (leaf 59926403964941)) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 103915728511147) (leaf 103915460059301)))))) (.fork (.fork (.fork (.fork (leaf 130303739125925) (leaf 103915460059277)) (.fork (leaf 130304812884139) (leaf 103915728511141))) (.fork (.fork (leaf 130304007577765) (leaf 130304812916909)) (.fork (leaf 103915460010125) (.fork (leaf 130304812884133) (leaf 6936768500368374268044))))) (.fork (.fork (.fork (leaf 8707709976289488486564) (leaf 8707655931444491223180)) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132))) (.fork (.fork (leaf 8707709976289488437388) (leaf 1433647)) (.fork (leaf 26941189349391) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 97318524510375) (leaf 105015240155303))) (.fork (.fork (leaf 131403519221927) (leaf 131403384971431)) (.fork (leaf 131404458746027) (.fork (leaf 105015105872015) (leaf 131404458746023))))) (.fork (.fork (.fork (leaf 8781505959783715651750) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750))) (.fork (.fork (leaf 1450033) (leaf 35737416622125)) (.fork (leaf 35737416622121) (.fork (leaf 35737416622097) (leaf 35737416605737)))))) (.fork (.fork (.fork (.fork (leaf 26941055115281) (leaf 35737416605713)) (.fork (leaf 35737416572945) (leaf 97318524526737))) (.fork (.fork (leaf 132503030849709) (leaf 97318524493969)) (.fork (leaf 132503030849705) (.fork (leaf 132503030849681) (leaf 132503030833321))))) (.fork (.fork (.fork (leaf 132503030833297) (leaf 132503030800529)) (.fork (leaf 8855301943827497320616) (leaf 8855301943827497287824))) (.fork (.fork (leaf 63225878437923) (leaf 63225878437907)) (.fork (leaf 133602945179827) (.fork (leaf 133603213615283) (leaf 133602810945699)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133602810945683) (leaf 133603213631667)) (.fork (leaf 133602945163427) (leaf 133602945163411))) (.fork (.fork (leaf 133603213598883) (leaf 133603213598867)) (.fork (leaf 99517816152213) (.fork (leaf 103916265447589) (leaf 103916265447573))))) (.fork (.fork (.fork (leaf 101716973625493) (leaf 103915996881045)) (.fork (leaf 134702859460773) (leaf 134702322458773))) (.fork (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)) (.fork (leaf 9002857885867424759956) (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)))))) (.fork (.fork (.fork (.fork (leaf 9002857885867424645268) (leaf 1499191)) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158))) (.fork (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)) (.fork (leaf 9076653869361651826838) (.fork (leaf 9076653868811560468630) (leaf 1515577))))) (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (leaf 66524279021593))) (.fork (.fork (leaf 101717107974313) (leaf 101717107974297)) (.fork (leaf 136901614297269) (.fork (leaf 101717107875993) (leaf 136901614297257)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136901614297241) (leaf 101716973658265)) (.fork (leaf 136901614280873) (leaf 136901614280857))) (.fork (.fork (leaf 136901614182553) (leaf 9150449853405299277976)) (.fork (leaf 1531963) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770))))) (.fork (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 94905178115550791936065562) (leaf 138001528627387))) (.fork (.fork (leaf 103916399583387) (leaf 105015911211163)) (.fork (leaf 102816351084699) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)))))) (.fork (.fork (.fork (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)) (.fork (leaf 9224227823600260169882) (leaf 1548349))) (.fork (.fork (leaf 35738222026797) (leaf 35738222026781)) (.fork (leaf 68723839311931) (.fork (leaf 33539064438813) (leaf 68723570860077))))) (.fork (.fork (.fork (leaf 68723570860061) (leaf 35738221912093)) (.fork (leaf 68723839311917) (leaf 68723839311901))) (.fork (.fork (leaf 68723570745373) (leaf 103916399665325)) (.fork (leaf 139100906021045) (.fork (leaf 139100905971885) (leaf 9298023808194401697948)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9298023808194401632412) (leaf 9298023808193998979228)) (.fork (leaf 1564735) (leaf 35738356244527))) (.fork (.fork (leaf 35738356244511) (leaf 35738356146207)) (.fork (leaf 34638576082975) (.fork (leaf 105015911309487) (leaf 105015911309471))))) (.fork (.fork (.fork (leaf 140200551866551) (leaf 105015911243935)) (.fork (leaf 140200551866543) (leaf 140200551866527))) (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 140200551833759) (.fork (leaf 140200551768223) (leaf 9371810785588751483038)))))) (.fork (.fork (.fork (.fork (leaf 35737953509409) (leaf 70922862534705)) (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712))) (.fork (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)) (.fork (leaf 96718788228421268019740704) (.fork (leaf 96718788228420168508112928) (leaf 1613893))))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 97926681115943860034904130)) (.fork (leaf 97926681079912863791333380) (leaf 117111747322053))) (.fork (.fork (leaf 125907840344261) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125908377247941)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 117111747289221) (leaf 125907840311429)) (.fork (leaf 125908377182341) (leaf 7822338331541218279556))) (.fork (.fork (leaf 8412634141899923931268) (leaf 70)) (.fork (leaf 198) (.fork (leaf 4899528711) (leaf 5839052807))))) (.fork (.fork (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)) (.fork (leaf 13893181639) (leaf 14430052551))) (.fork (.fork (leaf 15503794375) (leaf 14430101703)) (.fork (leaf 15503843527) (.fork (leaf 15503909063) (leaf 15503777927)))))) (.fork (.fork (.fork (.fork (leaf 69521130762156212991049862) (leaf 1646665)) (.fork (leaf 44535120453701) (leaf 57729259987013))) (.fork (.fork (leaf 57729796874311) (leaf 57730333745223)) (.fork (leaf 48933166964745) (.fork (leaf 57729259986953) (leaf 114912455614661))))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 110514274869385) (leaf 119311039013063))) (.fork (.fork (leaf 128107132035271) (leaf 114912455614601)) (.fork (leaf 128107668906183) (.fork (leaf 119310502125705) (leaf 128106595147913)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8560262142083443753096) (leaf 74)) (.fork (leaf 202) (leaf 6107537483))) (.fork (.fork (leaf 7181393995) (leaf 817072465783336024931681452042)) (.fork (leaf 13893214411) (.fork (leaf 14698520779) (leaf 15772262603))))) (.fork (.fork (.fork (leaf 13758980235) (leaf 14698537163)) (.fork (leaf 15772278987) (leaf 15772377291))) (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (.fork (leaf 1679437) (leaf 44535388921925)))))) (.fork (.fork (.fork (.fork (leaf 44535388921869) (leaf 59929625469003)) (.fork (leaf 51132458688525) (leaf 114912724082885))) (.fork (.fork (leaf 121510062301387) (leaf 114912724082829)) (.fork (leaf 121509793849541) (.fork (leaf 130305886871749) (leaf 112713566560397))))) (.fork (.fork (.fork (leaf 130306960629963) (leaf 121509793849485)) (.fork (leaf 130305886871693) (leaf 8707854109071898083468))) (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 114912858300615)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 113813078204559) (leaf 1712209))) (.fork (.fork (leaf 101553901283135817486237712) (leaf 132505178579145)) (.fork (leaf 132505178579089) (.fork (leaf 132505178546321) (leaf 8855446076609906966728))))) (.fork (.fork (.fork (leaf 8265082710607389065360) (leaf 1728595)) (.fork (leaf 133605092925651) (leaf 133605361361107))) (.fork (.fork (leaf 133604958691475) (leaf 133605361377491)) (.fork (leaf 133605092909203) (.fork (leaf 133605361344659) (leaf 8043744303020015894674)))))) (.fork (.fork (.fork (.fork (leaf 1744981) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 119311307530389) (leaf 121510330785989))))) (.fork (.fork (.fork (leaf 121510330785941) (leaf 117112149942421)) (.fork (leaf 121510599237829) (.fork (leaf 119311307415701) (leaf 121510330671253)))) (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9003002018649834291348) (leaf 1761367)) (.fork (leaf 52232775721031) (leaf 65426915254343))) (.fork (.fork (leaf 52232641372183) (leaf 122610110881991)) (.fork (leaf 119311441649815) (.fork (leaf 122609976631495) (leaf 118211661586583))))) (.fork (.fork (.fork (leaf 122609976533143) (leaf 135804116066455)) (.fork (leaf 9076798002144061571222) (leaf 1777753))) (.fork (.fork (leaf 66526426882133) (leaf 66526963769431)) (.fork (leaf 66526426882073) (.fork (leaf 66526963769429) (leaf 53332287332377)))))) (.fork (.fork (.fork (.fork (leaf 66526426865737) (leaf 66526426865689)) (.fork (leaf 66526963769417) (leaf 53332287234073))) (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136903762043033))))) (.fork (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (leaf 136903761928345))) (.fork (.fork (leaf 9150593986187843240136) (leaf 8265118743802991411352)) (.fork (leaf 9150593986187843240088) (.fork (leaf 9150593986187843141784) (leaf 9150593986187708924056)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1794139) (leaf 52233044189259)) (.fork (leaf 51133398212635) (leaf 122610379350219))) (.fork (.fork (leaf 121510733439179) (leaf 121510733373595)) (.fork (leaf 122610245066955) (.fork (leaf 122610245001371) (leaf 120410684874907))))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 9224371956933029675162)) (.fork (leaf 1810525) (leaf 68725987057755))) (.fork (.fork (leaf 53332555816989) (leaf 68725718605909)) (.fork (leaf 51133398294557) (.fork (leaf 68725718605853) (leaf 68725987057749)))))) (.fork (.fork (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 53332555702301) (leaf 68725987057693))) (.fork (.fork (leaf 51132995575837) (leaf 68725718556701)) (.fork (leaf 68725718491165) (.fork (leaf 139103053766869) (leaf 139103053717709))))) (.fork (.fork (.fork (leaf 8265136760400524181660) (leaf 9298167940976811344028)) (.fork (leaf 9298167940976811278492) (leaf 9298167940976408625308))) (.fork (.fork (leaf 1826911) (leaf 53332690034719)) (.fork (leaf 53332690001951) (.fork (leaf 105785658223678075989245982) (leaf 140202699612375)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122610245099679) (leaf 140202699612319)) (.fork (leaf 140202699579551) (leaf 9371954918371161194702))) (.fork (.fork (leaf 8265145767599913156766) (leaf 9371954918371161129118)) (.fork (leaf 9371954918370892693662) (.fork (leaf 53332690051161) (leaf 106390194929471084095537232))))) (.fork (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))) (.fork (.fork (leaf 1859683) (leaf 63228831637603)) (.fork (leaf 63229100073059) (.fork (leaf 63228697403427) (leaf 133606166798563)))))) (.fork (.fork (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 133606435250403) (leaf 133606435217571))) (.fork (.fork (leaf 8634112179769926238370) (leaf 1876069)) (.fork (leaf 107598678076773038304280612) (.fork (leaf 107598382910851810972958756) (leaf 107598678076771388835266596))))) (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 128108474425509)) (.fork (leaf 130307497681093) (leaf 130307497681061))) (.fork (.fork (leaf 125909316706469) (leaf 134705812644005)) (.fork (leaf 128108474179749) (.fork (leaf 134706081079493) (leaf 9003074085041039229124)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076))) (.fork (.fork (leaf 9003074085041038983332) (leaf 61029942616135)) (.fork (leaf 57731273252903) (.fork (leaf 61029808136231) (leaf 135805324288199))))) (.fork (.fork (.fork (leaf 128108608413863) (leaf 131407143526599)) (.fork (leaf 127008828350631) (leaf 135805726941383))) (.fork (.fork (leaf 131407143297191) (leaf 135805189808295)) (.fork (leaf 9076870068535266394278) (.fork (leaf 1908841) (leaf 66527500755045)))))) (.fork (.fork (.fork (.fork (leaf 66527500754985) (leaf 66527500738601)) (.fork (leaf 66527500509225) (leaf 132506789404901))) (.fork (.fork (leaf 136904835916005) (leaf 136905372803303)) (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 136905372803301))))) (.fork (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899593) (leaf 136904835899561))) (.fork (.fork (leaf 136905372803273) (leaf 132506789159081)) (.fork (leaf 136904835670185) (.fork (leaf 9150634525732254580904) (leaf 9150666052579047833768)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 61030211084363) (leaf 59930564976683)) (.fork (leaf 61030076604459) (leaf 131407546245323))) (.fork (.fork (leaf 130307900334283) (leaf 130307900137643)) (.fork (leaf 131407411962059) (.fork (leaf 131407411765419) (leaf 129207851638955))))) (.fork (.fork (.fork (leaf 138004481532075) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (leaf 68726792478821))) (.fork (.fork (leaf 59930565189677) (leaf 68726792478765)) (.fork (leaf 68726792429645) (.fork (leaf 68726792429613) (leaf 59930162339885)))))) (.fork (.fork (.fork (.fork (leaf 68726792233005) (leaf 110016382146554406048989228)) (.fork (leaf 132507057873125) (leaf 132507057873069))) (.fork (.fork (leaf 139104127639781) (leaf 130307900350637)) (.fork (leaf 139104127639725) (.fork (leaf 139104396091621) (leaf 132507057823949))))) (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091597)) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (.fork (leaf 139104127590605) (leaf 139104127590573)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 9298240007368016167116)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476)) (.fork (leaf 9298226494919463764140) (leaf 1957999))) (.fork (.fork (leaf 110621361578709332567834702) (leaf 132507192090855)) (.fork (leaf 140203907735787) (.fork (leaf 132507192090799) (leaf 140203907735783))))) (.fork (.fork (.fork (leaf 132507192058031) (leaf 140203907735727)) (.fork (leaf 140203773485231) (leaf 140203773452463))) (.fork (.fork (leaf 8855513644349823500462) (leaf 9372022478413690945710)) (.fork (leaf 141303419363565) (.fork (leaf 141303419363561) (leaf 141303419363537)))))) (.fork (.fork (.fork (.fork (leaf 141303419363505) (leaf 141303419347177)) (.fork (leaf 141303419347153) (leaf 141303419347121))) (.fork (.fork (leaf 141303419314385) (leaf 141303419314353)) (.fork (leaf 8892402629997261095088) (.fork (leaf 114) (leaf 242))))) (.fork (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679267) (leaf 7852679251))) (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (.fork (leaf 7986896979) (leaf 7986896947)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 8255332403) (leaf 7718330451))) (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 16577896691) (.fork (leaf 16846332147) (leaf 16443662563))))) (.fork (.fork (.fork (leaf 16443662547) (leaf 16443662515)) (.fork (leaf 16846348531) (leaf 16577880291))) (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (.fork (leaf 16846315731) (leaf 16846315699)))))) (.fork (.fork (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))) (.fork (.fork (leaf 2007157) (leaf 68727597867123)) (.fork (leaf 66528306159717) (.fork (leaf 66528306159701) (leaf 68727329415269))))) (.fork (.fork (.fork (leaf 68727329415253) (leaf 64329148571733)) (.fork (leaf 139104933028083) (leaf 136905641320677))) (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576229) (.fork (leaf 139104664576213) (leaf 139104664576181)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 9298276040562678857908))) (.fork (.fork (leaf 2023543) (leaf 66528440377447)) (.fork (leaf 66528440377431) (.fork (leaf 140204444672243) (leaf 136905775538407))))) (.fork (.fork (.fork (leaf 136905775538391) (leaf 136905775538359)) (.fork (leaf 140204310421735) (leaf 140204310421719))) (.fork (.fork (leaf 140204310421687) (leaf 135805995376823)) (.fork (leaf 135805995245751) (.fork (leaf 2039929) (leaf 113643749955258445950943320)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (.fork (leaf 141303956300009) (leaf 141303956283609)) (.fork (leaf 141303956185305) (.fork (leaf 141303956185273) (leaf 136904835801273))))) (.fork (.fork (.fork (leaf 9187586568371679461560) (leaf 2056315)) (.fork (leaf 68727732068459) (.fork (leaf 68727732068443) (leaf 68727732068411)))) (.fork (.fork (leaf 140204713140467) (leaf 139105067229419)) (.fork (leaf 139105067229403) (.fork (leaf 139105067229371) (leaf 140204578857195)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 138005018665147) (leaf 138005018534075))) (.fork (.fork (leaf 9372081034554964132026) (leaf 2072701)) (.fork (leaf 114852675792889672658419772) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))))) (.fork (.fork (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)) (.fork (leaf 141304224768237) (leaf 141304224768221))) (.fork (.fork (leaf 141304224768189) (leaf 141304224653533)) (.fork (leaf 141304224653501) (.fork (leaf 141304224522429) (leaf 139104127525053)))))) (.fork (.fork (.fork (.fork (leaf 9335178535360133824700) (leaf 141304358985951)) (.fork (leaf 141304358985919) (leaf 141304358953151))) (.fork (.fork (leaf 141304358887647) (leaf 9408965512754617893054)) (.fork (leaf 2105473) (.fork (leaf 70926889590881) (leaf 70926889590849))))) (.fork (.fork (.fork (leaf 70926889394241) (leaf 70926620958785)) (.fork (leaf 141304359002361) (leaf 141304359002353))) (.fork (.fork (leaf 141304358969585) (leaf 141304224751857)) (.fork (leaf 9482770506747171569856) (.fork (leaf 9482770506746634698944) (leaf 9482770504547611443392)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9482761497348356702400) (leaf 3187075)) (.fork (leaf 3195139) (leaf 3219847))) (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3260675) (.fork (leaf 3285391) (leaf 3416479))))) (.fork (.fork (.fork (leaf 3449251) (leaf 3457285)) (.fork (leaf 3482023) (leaf 3514795))) (.fork (.fork (leaf 3547567) (leaf 3211535)) (.fork (leaf 3277079) (.fork (leaf 3424537) (leaf 3490073)))))) (.fork (.fork (.fork (.fork (leaf 3522841) (leaf 3375389)) (.fork (leaf 3391773) (leaf 3440925))) (.fork (.fork (leaf 3490077) (leaf 3522845)) (.fork (leaf 3359007) (.fork (leaf 3408159) (leaf 3522847))))) (.fork (.fork (.fork (leaf 3178789) (leaf 3195173)) (.fork (leaf 3227943) (leaf 3309863))) (.fork (.fork (leaf 3408169) (leaf 3424553)) (.fork (leaf 3457321) (.fork (leaf 3506473) (leaf 3195179)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3326251) (leaf 3391789)) (.fork (leaf 3457325) (leaf 3359023))) (.fork (.fork (leaf 3457327) (leaf 3359035)) (.fork (leaf 3391803) (.fork (leaf 3506491) (leaf 3522875))))) (.fork (.fork (.fork (leaf 3350935) (leaf 3375425)) (.fork (leaf 3408193) (leaf 3440961))) (.fork (.fork (leaf 3473729) (leaf 3506497)) (.fork (leaf 3522881) (.fork (leaf 3547567) (leaf 3195205)))))) (.fork (.fork (.fork (.fork (leaf 3227973) (leaf 3162439)) (.fork (leaf 3211591) (leaf 3227975))) (.fork (.fork (leaf 3293511) (leaf 3162443)) (.fork (leaf 3195211) (.fork (leaf 3244363) (leaf 3293515))))) (.fork (.fork (.fork (leaf 3342667) (leaf 3178833)) (.fork (leaf 3211601) (leaf 3244369))) (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3539285) (.fork (leaf 3244383) (leaf 3318163)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3408225) (leaf 3440993)) (.fork (leaf 3490145) (leaf 3514795))) (.fork (.fork (leaf 3539297) (leaf 3391845)) (.fork (leaf 3424613) (.fork (leaf 3457381) (leaf 3244397))))) (.fork (.fork (.fork (leaf 3309933) (leaf 3211631)) (.fork (leaf 3482023) (leaf 3252619))) (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (.fork (leaf 3473785) (leaf 3506553)))))) (.fork (.fork (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (leaf 3375485))) (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (.fork (leaf 3473789) (leaf 3506557))))) (.fork (.fork (.fork (leaf 3539325) (leaf 3383707)) (.fork (leaf 67) (leaf 195))) (.fork (.fork (leaf 1138695) (leaf 9663807495)) (.fork (leaf 10200743943) (.fork (leaf 10201653272) (leaf 10603446279)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 10604306462) (leaf 11543830572)) (.fork (leaf 11677319175) (leaf 11678048302))) (.fork (.fork (leaf 12080021511) (leaf 12080701492)) (.fork (leaf 1695879) (.fork (leaf 14227767303) (leaf 14228185172))))) (.fork (.fork (.fork (leaf 15033171975) (leaf 15033491552)) (.fork (leaf 15301640199) (leaf 15301927012))) (.fork (.fork (leaf 16107044871) (leaf 16107233392)) (.fork (leaf 16643981319) (.fork (leaf 16644104312) (leaf 16912449543)))))) (.fork (.fork (.fork (.fork (leaf 16912539772) (leaf 17046683655)) (.fork (leaf 17046757502) (leaf 9664815120))) (.fork (.fork (leaf 10201686040) (leaf 10604339230)) (.fork (leaf 11543863340) (.fork (leaf 11678081070) (leaf 12080734260))))) (.fork (.fork (.fork (leaf 1138767) (leaf 1695883)) (.fork (leaf 14228217940) (leaf 15033171979))) (.fork (.fork (leaf 15033524320) (leaf 15301959780)) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 16643981323)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16644137080) (leaf 16912449547)) (.fork (leaf 16912572540) (leaf 17046683659))) (.fork (.fork (leaf 17046790270) (leaf 83572547584016)) (.fork (leaf 86871082516496) (.fork (leaf 94567664025616) (leaf 95667175669776))))) (.fork (.fork (.fork (leaf 98965710602256) (leaf 9664323600)) (.fork (leaf 13892714512) (leaf 116557896908816))) (.fork (.fork (leaf 123154966773776) (leaf 125353990062096)) (.fork (leaf 131951059927056) (.fork (leaf 136349106503696) (leaf 138548129792016)))))) (.fork (.fork (.fork (.fork (leaf 139647641436176) (leaf 86871619387416)) (.fork (leaf 94568200896536) (leaf 95667712540696))) (.fork (.fork (leaf 98966247473176) (leaf 10201194520)) (.fork (leaf 13892780056) (.fork (leaf 116558433779736) (leaf 123155503644696))))) (.fork (.fork (.fork (leaf 125354526933016) (leaf 131951596797976)) (.fork (leaf 136349643374616) (leaf 138548666662936))) (.fork (.fork (leaf 139648178307096) (leaf 94568603549726)) (.fork (leaf 95668115193886) (.fork (leaf 98966650126366) (leaf 10603847710)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 13892829214) (leaf 116558836432926)) (.fork (leaf 123155906297886) (leaf 125354929586206))) (.fork (.fork (leaf 131951999451166) (leaf 136350046027806)) (.fork (leaf 138549069316126) (.fork (leaf 139648580960286) (leaf 95669054717996))))) (.fork (.fork (.fork (leaf 98967589650476) (leaf 11543371820)) (.fork (leaf 13892943916) (leaf 116559775957036))) (.fork (.fork (leaf 123156845821996) (leaf 125355869110316)) (.fork (leaf 131952938975276) (.fork (leaf 136350985551916) (leaf 138550008840236)))))) (.fork (.fork (.fork (.fork (leaf 139649520484396) (leaf 98967723868206)) (.fork (leaf 11677589550) (leaf 13892960302))) (.fork (.fork (leaf 116559910174766) (leaf 123156980039726)) (.fork (leaf 125356003328046) (.fork (leaf 131953073193006) (leaf 136351119769646))))) (.fork (.fork (.fork (leaf 138550143057966) (leaf 139649654702126)) (.fork (leaf 12080242740) (leaf 13893009460))) (.fork (.fork (leaf 116560312827956) (leaf 123157382692916)) (.fork (leaf 125356405981236) (.fork (leaf 131953475846196) (leaf 136351522422836)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 138550545711156) (leaf 139650057355316)) (.fork (leaf 14227767375) (leaf 14228774996))) (.fork (.fork (leaf 15033172047) (leaf 15034081376)) (.fork (leaf 15301640271) (.fork (leaf 15302516836) (leaf 16107044943))))) (.fork (.fork (.fork (leaf 16107823216) (leaf 16643981391)) (.fork (leaf 16644694136) (leaf 16912449615))) (.fork (.fork (leaf 16913129596) (leaf 17046683727)) (.fork (leaf 17047347326) (.fork (leaf 123159530176596) (leaf 125358553464916)))))) (.fork (.fork (.fork (.fork (leaf 131955623329876) (leaf 136353669906516)) (.fork (leaf 138552693194836) (leaf 139652204838996))) (.fork (.fork (leaf 125359358771296) (leaf 131956428636256)) (.fork (leaf 136354475212896) (.fork (leaf 138553498501216) (leaf 139653010145376))))) (.fork (.fork (.fork (leaf 131956697071716) (leaf 136354743648356)) (.fork (leaf 138553766936676) (.fork (leaf 139653278580836) (leaf 136355548954736)))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 9] (by decide)),(m.upC 1 0 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 35] (by decide)),(m.upC 3 1 [1, 11, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 19, 35] (by decide)),⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩,⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 37] (by decide)),⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 21, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩,⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩,⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 7 1 [6, 5, 23] (by decide)),(m.upC 7 1 [6, 3, 23] (by decide))⟩,⟨(m.upC 7 1 [6, 3, 39] (by decide)),(m.upC 7 1 [6, 15, 39] (by decide))⟩⟩,⟨⟨(m.upC 7 1 [5, 3, 39] (by decide)),(m.upC 7 1 [5, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 24] (by decide)),⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 41] (by decide)),⟨(m.upC 9 0 [11, 1, 41] (by decide)),(m.upC 9 0 [13, 1, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 26] (by decide)),⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 15, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [10, 15, 43] (by decide)),(m.upC 11 1 [10, 3, 27] (by decide))⟩,⟨(m.upC 11 1 [10, 27, 43] (by decide)),(m.upC 11 1 [9, 3, 27] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩,⟨(m.upC 12 0 [14, 8, 28] (by decide)),⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))⟩⟩,⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.upC 13 0 [12, 9, 45] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 13 0 [12, 5, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.upC 14 0 [12, 10, 6] (by decide)),⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 12, 10] (by decide)),(m.upC 14 1 [15, 12, 30] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [15, 12, 46] (by decide)),(m.upC 14 1 [15, 10, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 30, 46] (by decide)),⟨(m.upC 14 1 [12, 10, 6] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 14 1 [12, 6, 30] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩,⟨(m.upC 14 1 [10, 6, 30] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [10, 30, 46] (by decide)),(m.upC 14 1 [6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩,⟨(m.upC 15 0 [14, 13, 11] (by decide)),(m.upC 15 0 [14, 13, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 31] (by decide)),⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 31] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 7, 31] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 31] (by decide)),⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))⟩,⟨(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩⟩,⟨⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),⟨(m.upC 16 1 [17, 24, 0] (by decide)),(m.upC 16 1 [17, 0, 48] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 24, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 0, 48] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩⟩,⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 19, 21] (by decide)),⟨(m.upC 17 0 [19, 21, 1] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 25] (by decide)),⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),⟨(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)),(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 22] (by decide))⟩⟩,⟨⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 26] (by decide)),⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩,⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩,⟨(m.upC 19 0 [18, 17, 51] (by decide)),⟨(m.upC 19 0 [17, 23, 3] (by decide)),(m.upC 19 0 [23, 3, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.upC 19 1 [18, 17, 23] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 27] (by decide)),⟨(m.upC 19 1 [18, 17, 3] (by decide)),(m.upC 19 1 [18, 23, 27] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 19 1 [18, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [21, 22, 28] (by decide)),⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 16, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩,⟨(m.upC 20 0 [16, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 52] (by decide)),⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩,⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 21 0 [20, 17, 53] (by decide)),(m.upC 21 0 [20, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),⟨(m.upC 21 1 [20, 23, 29] (by decide)),(m.upC 21 1 [20, 17, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [20, 29, 5] (by decide))⟩,⟨(m.upC 21 1 [20, 29, 53] (by decide)),(m.upC 21 1 [23, 17, 29] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [23, 17, 53] (by decide)),(m.upC 21 1 [23, 29, 53] (by decide))⟩,⟨(m.upC 21 1 [17, 29, 5] (by decide)),⟨(m.upC 21 1 [17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.upC 22 0 [23, 20, 6] (by decide)),⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 18, 30] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 30, 54] (by decide)),⟨(m.upC 22 1 [18, 30, 6] (by decide)),(m.upC 22 1 [18, 30, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 31] (by decide)),⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [21, 19, 31] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 0 [21, 19, 7] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [19, 31, 7] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 55] (by decide)),⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩,⟨(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide)),(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 26, 56] (by decide)),⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩,⟨(m.upC 25 1 [24, 17, 9] (by decide)),⟨(m.upC 25 1 [27, 29, 17] (by decide)),(m.upC 25 1 [27, 29, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.upC 25 1 [29, 17, 9] (by decide))⟩,⟨(m.upC 25 1 [29, 17, 57] (by decide)),(m.upC 25 1 [17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [31, 19, 11] (by decide)),(m.upC 27 0 [31, 19, 59] (by decide))⟩,⟨(m.upC 27 0 [31, 11, 59] (by decide)),(m.upC 27 0 [19, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 59] (by decide)),⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩,⟨(m.sepC 28 (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.upC 28 1 [29, 30, 60] (by decide))⟩⟩,⟨⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.upC 28 1 [30, 20, 12] (by decide))⟩,⟨(m.upC 28 1 [24, 20, 12] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 31, 21] (by decide)),(m.upC 29 0 [28, 31, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 31, 61] (by decide)),⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.upC 29 0 [31, 21, 13] (by decide))⟩,⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 0 [31, 13, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 61] (by decide)),⟨(m.upC 29 1 [25, 21, 61] (by decide)),(m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide)),(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 14] (by decide)),⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 26, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 14, 62] (by decide)),⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 31 0 [27, 23, 15] (by decide)),(m.upC 31 0 [27, 23, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 1] (by decide)),⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩,⟨(m.upC 34 1 [38, 50] (by decide)),⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩,⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 3] (by decide)),⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [37, 44] (by decide))⟩⟩,⟨⟨(m.upC 36 0 [44, 52] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 38] (by decide)),⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 44] (by decide))⟩,⟨(m.upC 36 1 [38, 52] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩,⟨⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 55, 7] (by decide)),⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.sepC 40 (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 41 (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),⟨(m.upC 41 1 [40, 43, 9] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 41 1 [40, 45, 9] (by decide)),(m.upC 41 1 [40, 33, 9] (by decide))⟩,⟨(m.upC 41 1 [43, 45, 33] (by decide)),⟨(m.upC 41 1 [43, 33, 9] (by decide)),(m.upC 41 1 [45, 33, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 58] (by decide))⟩⟩,⟨⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 59, 11] (by decide)),⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)),⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [46, 40, 36] (by decide)),⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [36, 60, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 47, 13] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 13] (by decide)),⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [41, 37, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [37, 61, 13] (by decide)),⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩⟩,⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 14] (by decide)),⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide)),⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.sepC 48 (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩⟩,⟨⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 51, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.upC 49 1 [48, 53, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [48, 33, 17] (by decide)),(m.upC 49 1 [51, 57, 17] (by decide))⟩,⟨(m.upC 49 1 [51, 33, 17] (by decide)),⟨(m.upC 49 1 [53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [51, 34, 18] (by decide)),⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [48, 34, 18] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 19] (by decide)),⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [59, 35, 19] (by decide)),⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 48, 36] (by decide)),⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 37] (by decide)),⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 61, 21] (by decide)),⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 37, 21] (by decide)),⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩,⟨⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)),(m.upC 54 1 [55, 52, 50] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 62] (by decide)),⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 63] (by decide)),⟨(m.upC 55 1 [54, 51, 63] (by decide)),(m.upC 55 1 [54, 63, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 55 1 [54, 63, 23] (by decide)),(m.upC 55 1 [53, 51, 63] (by decide))⟩,⟨(m.upC 55 1 [53, 63, 39] (by decide)),(m.upC 55 1 [53, 63, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [51, 63, 39] (by decide)),(m.upC 55 1 [51, 63, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩,⟨⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))⟩⟩,⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 42, 26] (by decide)),⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [58, 63, 51] (by decide)),(m.upC 59 1 [57, 63, 43] (by decide))⟩,⟨(m.upC 59 1 [63, 51, 43] (by decide)),⟨(m.upC 59 1 [63, 51, 27] (by decide)),(m.upC 59 1 [51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩,⟨(m.upC 60 0 [61, 56, 52] (by decide)),⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 44] (by decide)),⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩,⟨⟨(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.upC 61 1 [60, 63, 53] (by decide)),(m.upC 61 1 [60, 63, 45] (by decide))⟩⟩,⟨⟨(m.upC 61 1 [60, 63, 29] (by decide)),(m.upC 61 1 [63, 53, 45] (by decide))⟩,⟨(m.upC 61 1 [63, 53, 29] (by decide)),⟨(m.upC 61 1 [63, 45, 29] (by decide)),(m.upC 61 1 [53, 45, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.upC 62 1 [63, 60, 46] (by decide))⟩,⟨(m.upC 62 1 [63, 60, 30] (by decide)),(m.upC 62 1 [63, 58, 30] (by decide))⟩⟩,⟨⟨(m.upC 62 1 [63, 54, 46] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.sepC 63 (by decide)),⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩,⟨(m.upC 63 1 [62, 61, 59] (by decide)),(m.upC 63 1 [62, 61, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [62, 59, 55] (by decide)),(m.upC 63 1 [61, 59, 55] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide)),⟨(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide)),(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 0 3 (by decide)),⟨(m.conC 3 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 8 (by decide)),(m.bitC 1 3 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.bitC 6 1 (by decide))⟩,⟨(m.bitC 10 3 (by decide)),⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 11 5 (by decide)),(m.bitC 13 0 (by decide))⟩,⟨(m.bitC 13 1 (by decide)),(m.bitC 13 2 (by decide))⟩⟩,⟨⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩,⟨(m.bitC 14 0 (by decide)),⟨(m.bitC 14 1 (by decide)),(m.bitC 14 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 17 0 (by decide)),(m.bitC 17 1 (by decide))⟩,⟨(m.bitC 18 2 (by decide)),(m.bitC 18 4 (by decide))⟩⟩,⟨⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩,⟨(m.bitC 19 3 (by decide)),⟨(m.bitC 19 4 (by decide)),(m.bitC 20 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 20 5 (by decide)),(m.bitC 21 1 (by decide))⟩,⟨(m.bitC 21 3 (by decide)),(m.bitC 22 0 (by decide))⟩⟩,⟨⟨(m.bitC 22 3 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 28 1 (by decide)),⟨(m.bitC 28 4 (by decide)),(m.bitC 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩,⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩⟩,⟨⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩,⟨(m.bitC 31 5 (by decide)),⟨(m.conC 11 (by decide)),(m.bitC 33 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 33 2 (by decide)),(m.bitC 34 0 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩,⟨⟨(m.bitC 34 4 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),⟨(m.bitC 36 2 (by decide)),(m.bitC 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 39 0 (by decide))⟩,⟨(m.bitC 39 1 (by decide)),(m.bitC 39 2 (by decide))⟩⟩,⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 41 5 (by decide)),⟨(m.bitC 46 2 (by decide)),(m.conC 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.bitC 47 5 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),⟨(m.bitC 49 3 (by decide)),(m.bitC 53 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 53 4 (by decide)),(m.bitC 54 1 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩,⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 61 5 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩,⟨(m.pairC 2 0 11 0 (by decide)),⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩,⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 25 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩,⟨(m.pairC 2 1 38 1 (by decide)),⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩,⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩,⟨(m.pairC 2 0 59 0 (by decide)),⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩,⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩,⟨(m.pairC 4 1 21 0 (by decide)),⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 38 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩,⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩,⟨(m.pairC 4 0 55 0 (by decide)),⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩,⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩,⟨(m.pairC 7 0 14 0 (by decide)),⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 25 0 (by decide)),(m.pairC 7 0 38 0 (by decide))⟩,⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩,⟨(m.pairC 7 0 55 0 (by decide)),⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩,⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩,⟨(m.pairC 11 0 38 1 (by decide)),⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩,⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩,⟨(m.pairC 14 0 22 0 (by decide)),⟨(m.pairC 14 0 25 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩,⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩,⟨(m.pairC 14 0 61 0 (by decide)),⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 25 0 (by decide)),(m.pairC 21 0 38 0 (by decide))⟩,⟨(m.pairC 21 0 38 1 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩,⟨(m.pairC 21 0 55 0 (by decide)),⟨(m.pairC 21 0 59 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩,⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩,⟨(m.pairC 22 0 49 0 (by decide)),⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩,⟨(m.pairC 25 0 38 0 (by decide)),(m.pairC 25 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 47 0 (by decide))⟩,⟨(m.pairC 25 0 49 0 (by decide)),⟨(m.pairC 25 0 55 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩,⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩,⟨(m.pairC 38 0 49 0 (by decide)),⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩,⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩,⟨(m.pairC 38 1 62 0 (by decide)),⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩,⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩,⟨(m.pairC 47 0 59 0 (by decide)),⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩,⟨(m.pairC 49 0 61 0 (by decide)),⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,28589718409229,46181904453646,81366276542479,46182978195472,81369497767953,310099059052562,327691245096979,362875617185812,433244361363477,327692318838806,362876690927639,433245435105304,362878838411289,433247582588954,433251877556251,50583172648990,332092513292319,340888606314528,393665164447777,464033908625442,340889143185443,464034445496356,393666775060517,464035519238182,94568470122535,367281180872744,376077273894953,393669459939370,499222576205867,376077810765868,393669996810285,499223113076782,499224186818607,19596021808,23354118193,27649085490,55572729908,57720213557,62015180854,57720410167,62015377464,62015639609,62013018170,178140481753148,230917039886397,230919187501118,230921334984767,195732665831488,230917037920321,459649822396482,477242008440899,512426380529732,442056560644165,477244156055622,512428528144455,459649820430408,512430675628105,477242006474826,512426378563659,24430153804,28725579853,398961164933269543421546575,55572861008,58794086481,63089053778,55033827411,58794152020,63089119317,63089512534,63086891095,34536232497912903700569,178141555495002,178141553659995,239718501879900,204529832726621,459650896138334,486040249208927,459650894303328,486039175204961,521223547293794,450852653797475,521227842523236,486039173369957,521223545458790,21745864808,25503961194,29798928492,21206896750,56109797488,59867893874,64162861172,55570829430,32174977212080062009463,208931102888056,261707661021305,208930563919994,490440443531387,477245765030012,490439906529405,472846644777086,490439904563327,543216462696576,208932176760961,204533591281794,490441517404291,486042933760132,486042931925125,490440980271238,490440978436231,481642737930376,552013629591689,34536448719079703908490,244119770468491,230925091967116,543221297156238,512434432610447,525628574109840,508035312357521,543222907768978,525628572143763,543220758188180,244120844341397,239722258862230,244120305373335,525630184984728,521231601340569,521231599505562,525629647851675,525629646016668,516831405510813,552017925083294,31947657375,33021399200,31410196641,31409672354,31408623779,33021464740,31946543270,31945494695,33020809384,33020285097,26576785580,22281818285,66311590062,67385331887,65774129328,65773605041,65772556466,67385397427,66311000244,66310475957,66309427382,67384742071,67384217784,67383169209,60941766842,60940718267,56645750972,302267762492004626020765885,274910391472318,266113224183999,266113223659712,274909317206209,274909316681922,257312835670211,556419732115652,547622564827333,547622564303046,547622563254471,556418657849544,556418657325257,556418656276682,538822176313547,538822175264972,538817880297677,266113761120462,266113760596175,560817778692304,547623101763793,547623101239506,547623100190931,560817240772821,560817239724246,543220758712535,543216463745240,274910928015577,274910927491290,274910926442715,560818852565212,556420268658909,556420268134622,556420267086047,560818315170016,560818314645729,560818313597154,552017925607651,552013630640356,379611858025047785011482854,25962752060549764298613802255945960,25962752060549764190503218990452970,3723878398533908715133967536364,290175845748689986590642413,35421892403824187412720,295012731564574974149791986,2525699939344351588941450088692,25962752021863400147132925538177269,299836922110807978763194615,394127675786517427570020602,295005647204103767823323389,30506011840789485172599468301488387,25962752021863695240977312612389124,311907879299243541086212358,23909610725211147211015,2416152841,4026765579,6174249228,10469216525,36780085519,38390698257,40538181907,44833149205,3490025751,4026896665,7248122139,11543089437,37853958431,38390829345,41612054819,45907022117,129756063437094,129756062912807,402469848453416,411265941475625,398071264547114,398071264022827,411266478346540,402469311058221,402469310533934,411265404080431,411265403556144,391706724463775440139620657,391706724319651455163306290,31289353326164871090483,33650536567599693697332,394124871286943072905269557,33945864629959086248246,472847183614263,481643276636472,468448598135097,481643813507386,472846644646203,481642737668412,226526510551357,235322603573566,222127925072191,508035851194688,516831944216897,503637265715522,516831405248836,25962752060549764190503219527389510,2525699939344351588937154498887,25962752060549764262585005237047625,2357267556681259372349974155594,2476167837747515523381427867980,110874169677,86178107726,2476177510334501902959153615183,37635807919851809476945,379619974628471217820340563,305892768649057683332469077,257527913381994995692802391,2079965361398734984301899256153,276870726549865660946780507,19797899952565706490440786109403486,111947911520,1399406601705811616492400286812954677154149,20203726429766389912307142815322475,295012141304800008190693740,114094936429,473913975381508598435877230,2476177510334555939557612818799,3723878398829110705291095970161,2060145022143449308805405741426,2476177510334592010144664064371,116241895796,116243075445,301056917940763964056211831,291385511383846930658562425,36750364204313750999419,295010370147117758516138365,2387033736919700929549111398782,278084965896596592349352320,19797493857452180194914308276294018,33650536567599694778755,31288614639056880046469,3268312835528038054057002471815,291386101679666085457367433,102286266763,113023685004,102284235149,2436495720376259463441191375246,297423793991242605182685583,308311653576219430940381585,28042366043830084112787,229723062631056051436032404,102284431765,3773395991840173693419877044630,696981374102783336584288512231770890441111,3119763651097492908273139454360,696979375635865440794415236090395668844953,478750269027835068952154522,484784271504135513069195676,102285480350,696981374102783342633197795423551758406048,3819501137640591778,101211738532,696981373615926277934134157719443315626405,308304126367774272855937448,2525627403204806843238224007593,162185370026511246986551563982979010986,113022505387,27747218134252147839405,308303240906006947791933873,470287788290532664729211315,105505984948,1938474340153056681989179226570437772317110,67797605706495997883648211980384342458,301055294375075096216506813,3773371812585659403319760785856,1992894264339822927009259099388007521128900,302266581756288517379789253,105505788358,3763492480381354750471275680199,111948763594,301056475002715806500065741,37192671763905632932303,111950074320,284130628156466261864092115,3525797111177821447951515521492,37634727005355653272021,301050276302176920407773654,114095002071,284125610047548079492993497,295012731672674566863458778,101211345371,46773449806549502104435078530350984275945695023584,2079960525695456527984223687137,2466266734841771506305476989413,165507466301828424719526007485348647398,302259054529800367040696807,297430878405763610013012456,2466237713242430244858865783273,2357267557714277038278685790700,3169281252668854067275066937837,2436495720376259463441191571950,2466273982050450724810612576751,36749283289814641971698,302259202175839138057359860,308303240906033336071000565,308303093296051949375623670,37634654943360616010231,1822452069906183584195434549752,114094805497,295011697718145550341771770,696981374102783336584288512231770889916924,302266581756288516842918397,304684728327017044555895295]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 120801963908370035497189663131623843019008008602273498965793988737581277028130254478148424293090853729514202626372958684871461185206354852144846566759244352532586997642078372487480578674862447724349562218708775260679294752471713777239331817142339077161322879068374446565603675270925423649937753889268686533875827829474745511594953939341331575611525718143299689834430650241279040473645011548932359425890479702251815488110077500013208166973938726496230638499012133803093154110549225840688471046252957900796558468975302638017699723793461555871030930636841953480412279933515571498371473174991494580444344736384308654677404823289198992901237520887142029578906876016428142613130020884413599539820360577747742819810794740667043369103083923098696523390102522985234917970533064701548757917526207108658697805416614980297151289503703297706647338648529022370019491294338297020100389919261655272611903669614463497270161101296956037355145286311728665658504515682339599500530412161840980054637779262214916228232418966871469994194183306172132946503663713925572644864934705383634138295650203537074198141296990402338976770831473656341164306579574601447976977966000360319917813167078656868502400362112715597422959035044035807513817342534691753894517301739813974273821399673485668003587191853433974565821651883079332739100321307808234359798138296671430583474735212205765739529462583114703683716620177552834868424735297360604224289647678373507637630549754393124773582641185585132531436656689695498597662124035830110141114502772879220056616753316653635647617819691714035953505248903044538308147201682960347371745235994292845676712672903665158438649747830803766198085527882529680703952152498690759787172006319647652849348293026514062640236500758746448453577452446675433152664706909418703034576160549001100941461070531042742096182680674346165942790292023973562683800345822392212416133467262146880756370024359888297737271321366877907670738767621753897578815306351045213746322187729892720163996266439854213057954944249835549661115644029060254846840366464831478437330989280511424597274029712539709938081367497516528203572903166249192858393836577005406166598536547550170093459629050891694768838850436510162800168523663674403394634315631208017712020660915482877969229281578357394639937290949803853600155606749947958506571783729953052998976338756161730081607344036965137257514085456749365336181221896123597772476720917357842824602776326059473096683392800820756611170260638132577574282512860319957108359283946305771228310688508357027457786680396733202347925423733628299518637956869922296295231112825349802201819364708642526303003258062331012524540598711810184062144090030805749118682923663814986853778728551132223277387057608643283876719341854151128841813015797783961234196861020858152602325999374339163709749666843110664670393297213374518091587201803025928838463727941236859497952432348793332957487435089645745230358666859188875470657134517653679742176585697987811288896617103240314123140498866433902086247755548420287682239033338219774743108787691541269243110451329805087364006195535888832748913181480014308187023722748776020475707872819656735228537062814020886326550420150182456978218123491148760056757691693148559495542464301731316364999976033043736911406955790513741482048438521734568946806927162572519724548095272740113219726397054788231593328742437339993586291512969039976399342594412696149390933497807320783073950552645616002756418858211785704939182620075696849950430126403232684183145102079735200156094931019397958919761782460461169863735437712371465686712057201389908621542502779009713546898645400642370478788279314903659932653614422941426643045025759899789804896286049956199572245176024049361407814902973386670535344642418858279605417295359872644091913753825017456872939335810457754606053584851154433515011095945896354318135274809643788675652397844803429615786815309694084579713299680493793419191013549002724593218379709199190178993404659375114072159296947267641206260512707331887228753802340672242653375818050947244973788427627353268038514197811968777192962868433996023103722734138714408834027027497813003193017183609466936286257715574453878619638024272081659381296503327811188447722401809733802884161140407515263703569466574872946455930760210296685746400179612368901986065296623673190606082002758157576281470985814529060971882271501818355669821003401316820291134449059834323773812415890329656360962)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [307104350853677382780359169,37193104116044647141894,3733781915305984538622387294727,33650104160455031427593,25475914766626949163754738743677451,2357267558304590876233798455820,308312391481982579375968781,301058836456188620449813007,3773395991840173693417729036819,70456386216624323759461067773664432663,23041728506159402222755218484400664,111946928665,86177124890,696959437215928667054697933114253790024220,115170382365,94768239134,2436495720376259463445487063583,297423351269384840449135137,3367340786149004507199608328738,2436528362258832773967503987236,479948568225676996370371110,301058541254246842370396713,297423793991242607867564587,101210690092,479958604479581744309408302,400169500385016218778800687,70457359891139638563532955323616924210,110873776691,86177714740,115168023093,3733781910583005487027845075510,25475914766627096899847914417197623,308312981777792938081489464,302259497341767518455140921,4248764971648702732978275488314,2416735828444972180940004954683,115168154173,3119720129029576518541408604735,37635771961429442105921,253228318989209752806616308309103350344,696981374102783355927101626065835537732169,5575845155423065240348478011911237322539143763,2436488466673677722497690833509,195868859424670205243167335,227305210955793596409877096,303466651661380148934578793,27585315141253940271372237661835883,276871759909884336914338413,2436495720376259463440117633646,3723878398533908723922275439216,3723878398533908688737902826099,1350400623226967356942505512586711093482100,116242879093,28558900489821458297999871284515458,28558900523671824005096054492926595,1862074615562820714623477650052,102283252357,3773352469772257303686535320198,3773352469772257303688145932935,2436495720376259463445486867080,23041728506161468258095874416710282,85080734083956028483959120700346536588,3367345621852282965716307153549,2337458098053444064108645585550,696979375635865440794415236090395400508048,36749283285420354081429,3763492480381408725488492253846,31289353326164871647895,25962752089563983969367094224261785,2069166696128345225447508863902661367042715,213351479155282403686396023352931914401,3109780340941191465814249509538,25962752021863695313034906650448547,3763492480381300654490599133860,3763492480381300654491941311141,3763492480381300689674971222694,111947453095,113021063848,86177518249,5575850602598093892719091464805437723013583534,36749337333016075899663,3109852885197285618142229107473,257527470516024240295744499,33650104151658132509687,2476177510334501825987165656056,305885979580639835958940665,305885979562621034839184378,305894981663805400258057211,113020539900,86176994301,51629137975059088887711237627584533179234174468909697527092222,110873252863]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 16357153331359336850161727167461537406698454864051008184049872380046392079306502584897889046278306182504320613246121667505286322643654101661981701677148998832513461700465654775589189599435101173994093442409535692058164546275317020105684457033427307898686909844719266613452126279274028797737355238001187834560139914973622238341373159221513708505587436407855555966307457627620053871376509694318447472615802188121862687474666720929436701871424305225307373773615595583362823912436023304853278008014879939619432389925866530839060775030808590972054446943592976078223734511813889813834141992396055639776092728801606900142735044371720461183547010505641502056605509282470797612434517208348123049497407304068445061025126346514344173656977799184690857782247349343191545576198472371452488524553456649873967695995197499309390453374014207786209838004858585680197716120249416599898626985974730787023325588526836849905921719642807001725405141835886990458647430453176328792341490184882407702802983051144050507641614975147247943422331945367579191375665496135949783041859925181103825640731431215809924883365984902898600357593224009874059723133891208571900959824195791723164449846261345541541537092789967502868776718444602167240230505999022105098738272312288570189837597444883021823249937462726227859578820176397428495141773203555365988096004093972344598006204728386646700078307755165601943701107377538104780643612809403000582297425612345666559082905848142673595404980986408393127607835640274731221963372271750690205566154139222571818762840250753500217125659624498804152371442206121876083377357225798790864474732562738460149322971160350180321958737847159114343447751219814253507538457070570517334413508916481487286440245668824928148782085150913500617051552238643435477046461623761003239887419549179438610554123208076774790795381065284177291643596382100882126295264487353549426366567385630572349317822830192252458342288135688596382343564183392169917947946307877071759660483621999666478895338772586781065079735741939264004466136667007645532868768491808098740030901666135623792064325744927686346502765830807501171373686044236532133116455436450829734641653018332014279912087834430514605341101874073303938049356894067070619394214600554788657022375197716408536369937176908626019967732845553348327254244942210312979793953307342469669544004874205878078168930071598112691870004653015054789619531589324441157168364822826999713179395852473818872977406900347713063111066418817732581264020004283537450821101669587867121113321231607250371732466203019164525989417558648414957021759049074573554289922259300243797092654989848726024747267505037329917516208495010939826333542040354011567398771507439249496366866937241914348668521052807091586347535388522047668955553118262810679511517926135464377787557523469937816046472823460701991069089509569464220574724941441090185546928240585763226579110858969535856064268623727042137275444627584827509997589808038247187079047609181281481605521932503852430378985508047965844711621498957757161602857227860905095388350163703155146615455440313995298389753658826717534108462436650152038635436383979302407284909996852362487047252942684299262)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2505867511273465499942878843906,295005647186089369313842179,769322779111442630178952255910186400826104566164395015,302259497341767517918794760,305885979634683029876970507,2416716485041508486718147040268,249922448552422044946299815446302037008,1822468994867658184605565195281,37339633152170875229203,3179184781248341435964895007766,3733781910583041515824864039960,2466199027616526871086307972122,116241765405,30506011840787714231125196656088094,295005647150034184015811615,3179184781248341394178352878624,23041728506159402222755220095013921,105504740386,232515972694485141165202266017313166967511216689043989568649544536367960069157,3464769506390290398902472146891742346803086650509340711680896161190951,34831632655246777521193,111949288491,2466271563903663596975080739884,2416744296976998214634350711853,276877368242553078756578352,156867484428278604078075700368811660340,696981374102783355927101626065837685216328,83086648750900355681845256572353123402,489630011036498777707058256,3723878399124258614864468776019,70456386216624325530816945786311742551,32470161148251430589529,1377629194593440915545604265296652741776474,25962752021863695096846731642180699,454574999821002989960434784,379620269776376397172642913,116241962260,299849025120578736619820309,16771543419802633422976904548427954256939881767,3464746467317030595225624156685064858308485889994038601354368473011501,454590495212163078945510702,2436495720376259463439580763439,19959772940113096557003625862894897,23909826915584906827059,297423793991242611088889140,33649779844097590302008,35420667275173707650362,36601258895891119215932,20284846164662158320711406885868863,23909718829193849738561,166172485690399667443894345174160053572,696981373615926245292694270235690526577989,383168100815253521239532163320635263188547134939370825,33059484033738884519243,1361288325845743537990507529104133618472273,23909772878986988361043,32321614270791040505173,696981373615698460698393135481845781009752,256314707179050564649096537,25962752021863695313034906650056026,302259497323733320948094299,2436488466673677744489534002524,3169357424292756897250105365853,285338963446067922303620447,37191554706249824998753,34240472037204135482723,3773395996563116707419159270756,301058836672403184003356005,32026394321216353146215,37486702611429177890153,470287197922664710911759723,459410703171527897864082797,212686865117708156677037263273415972208,295012731564574974148908402,25962752021863695313052498836493683,25962752089563983969364899496498548,22717170333583424789525594193958261,25713975909878090424172492886216156858128512867326887842747785,680637185043761743939122031412482794526090,30506011840789780536690616122512782,1125473186451626877995780006771354576774523099680019865,304684728561435151883965850,33060384698677232178588,2416724952245188739340851320222,85080734133502650030519274997690799519,696981374102595161235836397127582000616865,25962752094399687247816819125556643,3464762923568592079968513691072869575731450058032376133794999454045604,28558900523671824005096054224491941,422941679662461129174889641387974607029949676378429392583805277606,422945697007586746081098858067675849507631457207917006717337900455,422945697007586747542600495398578767711316289924200026373270443432,3464771152899429223999339075077863084232531164515730272798825029473705,3464748115835626727114748905509307281325461406213611402680738148947370,422944693235270431290921267246925096858129111623474461571072038315,422945898438803625533627923718494352730081003275719798665698514348,422940876193427025596837218319319269140260312343425676976042448301,422942884865967385019773875598738897445056078924834195004395001262,422939670965385880436945085530213611980780037270669218540027811247,3464749760134857897520693209097875320638719866459455707141592627189168,3464762924171316467169030448851335779442759728346380775780499416061361,422945697007586747543581777204590301691994048665437612707660338610,422939670622064969992784698949982726583244333213257354948922742195,3464731657776627792386271647435036576024356449918921054637417248495028,3464762925577485335610262356837487543801838854232696743111612057949621,232516303816527067031641534148101562006507062527140624983147991374876235437494,3464749760134735267937831744957358098273455437656625589114988642866617,3464762923568592079976186976229274365955075044637052713439814495409595,3763492480381408751883483223485,28559781940610704779424570532599230,85080409446555291025279223808734008767,188758245818256041771140290495912908225,32174472690159777060290,32174472690159508329923,30108185147923100734916,32173968282603196323269,32174472685761461818822,27451601799733551109575,34535655966782998517192,33945143970446965806537,34535439789602838222282,27451890065298370401739,34535655962384952006092,29517817271173190391245,31583672463447323907534,24795162540335207421391,29517817253581004346832,30107896891158669956561,36750039967126250624466,31436639013189729228243,406215605132538870822868436,360275537912893099765470677,336094070185619924984600022,442485446314837330271344087,355439244482743809409619416,423142632894712303955416537,28383337897848488301542588871806501142586636627405270052839228074833647067,308303831273901293110203868,253902021312832249476519389,295005647186089374683272670,297422908529495076428682719,151133585431458815287268832,308303240906033340366493153,279289906697023172663088610,28383230033379251339171312824662416890577300281689623837039325139417601518,297423793973223807016080880,3109856503562975099229216085489,2476177509596668168808595822066,30911660032861337989466484223645171,35049271596843900279592537636476404,236630168396478300677392952305434891765,680645825512462633388560897749691210175990,4209078345839049337029869606392,113023030777,105504937466,475112864947218479671547388,475123491568991181428037118,106578548223]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 10828512379985262530694603720707970258779654277607414337902865086557935178969898917940166288348788323360181301898910531906167365206552205138032402354816386106242685765442090957626918892573215688953704403263538296274832923527264500800006901536204851831043432107950821221684249350355097065734753595887197523471033783037668158274941732529294047709249275529952943490041981879718034075546761039639462697336473324714653259618235125091281592213567055861761747187375702830419228394830273019570922550753198789955633252699707188691627174273205990461943726240296900827271244363225210574906112658091259106266032702900802919401683603563749223617218867019342992264090648110709895097905622191891516785695668364797409749016385221512637787356930801574949412568519690122030332119680799070993469282289055312472109375711715218956364525223454580689056428365123495087121027737800270385571968392267523226727905707398187845617026404673759288617666434604282493893456892633444859467369561467296435939810111643432472573614190504203635862598686111242275550283183961671077112845078929319555980530468649634450192436210527804315305421953528162669488602572328707153558831607242864272539547593109016883016651243470142222720762903332542216842014577172552351857404253322879994075486437243287477554864465186225892825667372461646774309481056809979238241541662248079153476227448527143906692825111494748529030710465443425496690182160603756525303599348350906392917178330918823136810605094493379999823187714161881867097848384497429235189096006562032288780679442387441711770629455810647217747199159942413620837905017490632216560569348136325531395527005206998310020778595233957288150298715767193834064125464057573546332169068498052368572127604574153604929126476629262350196610920217210560311722957454610149470142953984296641148958203748760384313357791637093813821117469361329774851850377567234164559239898751701335307937744869233510902403249682723568371346542196596029868034162296438325012834178460759929219735961214087123195361214259427808068324394719198515093675533720031346268883197183408398560504165412105946665635877911184670693319054582853443494601256723113852468545406929868654241153521068875794272771075224938169009192467828108397068392859261630289942505472836460555524651311676011960345432830489962907765727632492539597249349723939286636772343851241684830516927170754910944034528595766090621826925720192226060265778294066483710425448636610104918926982725414780037409658863750856385563368146701356216962092229069852477222077702361713755585867965814767529105578700410618496309781589502923723314163744602966127967749256714521088351702636385355783916501187051775562317714090465688451978383829346379548058775744666513135114529523156167426585250750958963699701064328090346104697391606025840433231311447027814780692021392208400937178893944728910464504737724321375832786120329849438932650929978288697270459572891877883953995226948248129113717334685494533946027006645291722560636494996561812869122838993653589789694283194912770159540238196495339027995179510262379656473506045982094926416169571098616143410991587882941285301859399582928837408875672973195970672162822235059157119178517879690306180670976665161002373532692634160602083218482530119047929707622697284514999371887175334774510008475447982249112674593967804916736526335054584911130405050270955939464662803281529267799860412540371733267031999765325332117592430258089627158468319032269183673842884924975508937256996254381393726583195367383242505541468055595856338618238)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [489630601404366731524511234,422941679662461129174889641387975986233802724692018220996892726787,422941679662461129174889641387975337196695407838564654684851574276,422941679662461129174889641387974201381757603345020913638779557381,422941679662461129174889641392628365348688344853863241496879076870,422941679662461129174889641387974850418864920198474479950820709895,422941679662461129174889641387975012678141749411837871528830998024,422941679662461129174889641397945277331828008345478469738000455177,422941679662461129174889641387973633335582596299194724235727836682,422941679662461129174889641387973633335599522146239169564276332043,3464738239794881570200695942348301265514540090612401605261422895207948,3464738240598497753810674057375740126878222128389490197224639217702413,3464738239794881594150323674752221620506155153686262442011347290854926,422945697252789027237031233327131694719750206626607160376765093391,3464738239794881570200695942250291968473335103639712295467713630311952,422941679662461129174889641403926803312860129773545601509262005777,422941679662461129174889641387973633335620073885172618260246337042,422942885111211574004049034893470097685195792771368040489303315987,3464761278867503783889506933600767499041243081252885412392964365129236,3464767860885733068713675553477497728443302626277605078881214531540501,3464738239794881570200695942250297285385318243303203910695954751952407,30255578934535570724376,34682797512225863112217,4863953572553266716,51628377710591225233589765828712552262363671240166166445856287,51628377710591224519955022464623166992894621105138419989648930,32470161148247404025381,28383351367950602608002158686907327878247350980920497068954609982548907561,28383337897849894494963891139739612455679905679804551649098909599870653996,1198451700629332496592531134000,2505885652097600298778958632497,4169536812676645655879899420210,2416677798529620899475105158708,295012731564541987458782773,290167876593017188353742391,3464721778320697893795805328444586410218532428137452557289603470366267,285340734711818984811042366,291385954105665107338073663,295012731618624756815861315,249922448552422044946299815446302201412,4288455219806740665758913664582,3464721782338263710739563884578297831373667438562405900985804713268808,2476148492572930182314990343756,3819512132756706894,19554600181095744058267587171194447,2416735833167861145145346496080,15603912434870417850074006688097917113081581451830805591416961752660054479679821616724,2525695107773648276458404779605,1047163324318717497426732377431655179072960617443460768391762649566400845042179856344751707735,3464738239794538255279850867071427483650818355376187080561424132380248,26043881732822558899625518589285977,308312981777792936201655898,3763492480381300689674971223643,270825064199759061132023389,504140958497269177328211550,232515751838598752456189276065966171350027112434731475614430150045570459145826,2525699944067294602927847085667,3464749760938326919651649848506187270782190151943160349097902044255845,249913038346299138246847887147439756904,232514647330000680021370085065897233252323627094858073423330988599371405104746,295011698492852656843921004,696981374102832883205835612903788915725936,34683139858365310703218,302267467019816075650635380,1881891329073773311748234581626,473915451030958104606414459,2060145022143431263619228374652,35569592490168375711358,232514868320686801664279124362773460742717977529983690733840919719021837719168,25962752089563983969364895201007233,232514647329971055716274678147194975533982775403365850660425574159335358895749,3464721778320697887809494621937208057256239353331557308774505727825542,308312391481982578569746055,2436525944407211570107343935112,264782796933714012697237130,308303831273901288814614155,34978161647371867461260,167503012097160015910174668602534073997,295012731564508993519982222,2436488466673677744489534297745,696981374102476294813105850433238800832148,411048357058066173695497879,290175256011325970941253273,15603905024176264950068011764376644803471527819212868535033178585432825820535214479005,696981374102783355927101626065837685741214,308312391481967185406957215,297428516934256593191147169,2337483489923144791385045079716,3723878398533656513547049146022,31583672470044662273703,24339961177118137820708011818653353,3763492480381300674281539540652,279289906678997778231400110,422939670965394859903004846597743055420392246113541984589571856048,51628377710591225501313043085473039261955310881389899580085942,163513705180270131314024230653755332279,17769470778161000238398614088029882,3921925832277013384419533461180,34535493832798366832317,36306615475246240863935,27585225980556892053241344731944640,299847992103104139846981313,305890702469599640033040066,3723985993964926174641591162563,3109852882245806566348700849860,307100218566825491315857095,304674986644565520563869384,2268127411667122595333709862601,357857391305911442713319115,25962752021863400093065538874382028,28383378327897068621634269386441175985323478506739406854935349556428052174,4107742508908418767,422939670965385872398284530682397608624603440146049681212700530384,166172485690398457189837095243128575698,37045314008291889780436,5397357526731373475494443725714463767805499094,295012731672674566862411479,4169536812676645622885960160984,32911838036754411624153,1372175367907459352772892260992396011902682,2416724951802412882353000191707,2337507670653596706381431477981,295010370201160965587343070,1904769037846931837075074992589430126216283891002552614307558592772293504348886751,1388516896887678726222996641882120607733475,232515420325578354720274928244948378123597595355122244113155375339718208034532,1350403942564537833399225782042702287705829,37487080986365644445415,28383310919801271020306668190066734195602131168459060295824728286672361193,28383000808003960835676725727016186588535723343283458100082412039971968749,2387033729982698209565729756910,36455018197933184128752,256315592694814884812986097,1904761801062291294081046012595628949054693744207541419060250723064387283689838323,51628941764737447369729291778358240168516358638219483314820853,34831632655242214119159,3179184781248089192591434487544,1904756372424455542056818516144331911612993674081020383420472750663028367051101945,35126023839124121130748,230931840426270136929818366,28189921929233952085760,1372184672503439754331684607323863545419523,15603927253544184098773597550898612198721311676987537378856289404832198623924597987085,34978918342278345529104,1372184672503469469728330842999769879418641,25962752060549764262578405214033683,2812770241374834219821772183316,3109856503562993133419739551509,28042438110221288937239,3549179592655148825,1361287663909043520254777381361671472125723,2476149701350653376225279809308,1904769039061706615371253923901257286883545820793363567282275202987589205524125469,1904774466815997451062368148718360766383608978387357351537472179035521578513110817,422942282386845333612889331096945996027734936926740176015134201634,290167581445112009000785699,168822178809387606603971444087015479077,422939670965373899776871515925692008557007486782279442969329047334,1904761801062291294081046012658488500699177099753930097410756049744506311993628455,295009779833293012843763496,37192905966481298560810,736385646435851453441022134830014390995975022057887537,259947093583189105867265843,2476177510334664067738701993780,1904774466042826610692649039862313288298502959809154217316199189049841034034321205,2218654543006877775699351738167,290175255524937218701301560,290175846667452899757823802,3109856503120091105275994412859,19311171596153290128352630305920830,1904758181675863355095705584820738959565184931381424640371995298357470064070793025,301058541308287839143499587,229723062631075845329590085,36602375944750834128711,34093618750726335108937,305895130084535885419648843,422939670205163319305998223628750179334156695868547156104822298444,20852842772501821809555395412170573,3892234614885201898028365322063,4143813095423579984,25962752060549764298589608973473617,273244834714925284021344082,23041728512206245164304391738005331,168167626213903181131345639724951934806,3773395991840137655824617051991,696981372966780223431342817348940668376922,37634727000958949562204,3423140386208716638,304682366206947704148236128,304682365954746121257391970,32617194547928806299491,3763488853161210035830299432805,232516304059174816166236888037838500531822302394674969287887447393142240614251,10323273131373531958878941419881065943535282471914682128242,3464762925778352591142636141280232805993659950656335368867112001902452,15416493386690639870343116580034424,17525824341162468728607610947966843,222466703393909317098968957,304676020545159103629891455,33059411797997385455489,34241282748907394602883,5709671416650001251754816520731342320740636549,4327282089772413536474130110647077138121460557721512021107897733945225,276870726549892051369924491,67798741600669224645452894423341995917,3763492480381408725489834432398,24339485793635942417321298967959439,34535439789602838321040,299849025120578736619820946,295009779797257610433042324,33059303711606328694678,2386991415807583766335438624664,1904771752938730659147725887926771594883375483155032980704530899635073303217870747,232515420487362720304939799814144915473610462137600348718479584529067868592032,295010812923025336249751457,577178715886279451109385750502753301632931,270830820106540948193810341,3773352469772257303688146196390,19797493857452180447155474391046058,3109856504005751019983640270765,37634781048553328580526,36749337333015270102965,696981374102783336583550101968689448753079,1904750943013732113036063946064765213328746168218827969161761623796892897526060991,51628377710591225099774404936524308382543743711368338645882816,28558900518836120726619945607927745,25962752060549764298615998326020035,4080405121582948001592711845828,23123214745057472890819718314334151,3464721778320697857875748792342830870721134490489882144688874372110281,217632326569434120623265738,3763492480381156539303864473547,305885979526585640750290892,308303093296051953671116749,295005647150023188899534799,2387032521352044518912463149008,2387032521352242679496432883665,276876482852898334854223826,4288379048182855850182652729299,1904773562742534365252619182583841150112616950178594943801409853682627985697314772,1904773562742534365252619182583840784112786751894007944917201562977718949546727381,1904773562742386080608230193924454512718071015978360774960933412884592759720024023,3464736595495674931694200430411962307230740969323494571317327643449304,11151712112846314364934975364545932863846324187,37635789863667294771167,36306507388855183972321,2476167837747515523384649160674,297428369414349415783274468,3367452007324409046482048128997,2436557382677474330519436204008,297423794045288006176937961,579285906007988436431581652728403278976458865303760303301979674611,2476149696628070683185024571381,3464771155711644358245379426375565735960721927084955775457971651123191,34979170576848733149176,2476144861367676229619079419897,212694653870081251430629978591428777978,3464762924171193837586168984710818557077495299543550657753895431739388,302267762492004611255801853,35049241881443712377145271124760574,17039115854659694069526759918245887]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 7152726063491676822188716692651834675843013824597364532897900043535320341011121477927686962860783531709954473285056282988712132278511365487314683978139065978663769925983987719986134821702663679347923055211393847755796030513404096443539073301237597161555485535270521692042005120432387774212527904128086139900310840757717972464451937654893143951718443959144595392243159435820416985521834065072689121472702784520759927007436068669409562545421781345960669220335393364551147621541283614526662411107745227644391404263180513764475157742672832329228716342098219497162410623949957874244392241662987560591183612022678074354782040644577839878636717906075918937692909970403975655717487345581336347172248782089749871612620554861936720919956332425803299443289178003419913825640950523557798700480701106306714936570974538438368919683311631355869595487860586083375917243135419763904513378160655561891411617259499941525285601115761011777581052418643816438479288317553150307457020144469565663787120557172896412756862661821385178505887327973796237921584303705846820443966122917261736957468652827146318960381760610795786205671083020987225350083494355371870796547356531590020210776305375951629221584800347944106123358721954833542583847807070834602524812320307132979401169378162745512881313212844592995149953609253822161095781221237877494109752736606886231182669201991579977497918009501261246570192538346860223465473958162190741393488626630617784168860488701354052103312171537560357549960085845817050612224869101303563066164985622267026679874194602469172845170024082479932056498919000145540847980612527203315308471755247110579379748694945689753098882237318863673065846709682281464762008670753592791521542867770447591440693611471750512567811014354882686820634234464039749065955110225988194180317929295132020411492728887193316385246527910440510249026152069736910771426990359760370687485893166232619532158172654452133148737354333808435349975465089809322470017839833665229727748272360173264782200598331897752435396950109734897571105701929496764772561437024023676142122371445835253684197399871830064592086197906624410401619777273907902885130404482010566111837516134603700705462176444037865235500602447429415379087402286242110372922200325160145130940638612281685975863880172308388233142397978931955959987735550529766027830423529930399768305901638177316033316074366622012193828482775327602490858685700916618478820462031833563482529954237223163724475083888869796424680246800924142261356748599366394127448184320831893648375614274567050813285060034194002312106602621796147663968726250150404465816615609564794196977825738455380069131761341815218984665218474261670168170257294240976638412916323885870004511532851576408789163692969737876433927498326846839937530849569605514866446452188049896722046642063960356325848675204850082816424300702917678280635396979221024944382471788300726686799204906740195515920118387305522939032515709381103354626174504601210517641033227107124312201738158001855258624260265816228502778960556678035008465698922593601681171594073693051762479934524608867638465642246736902333498332153720320005314659573820251646238272711287980426247750150345957042057538804563501202497792479814069169123423278345067775702234772495685938680596558998409641812760375679588604397317898751936938306891446146725157261352033988293522020765475431724230059108761466588147043408881765802315359988151326855433306130164127476866118401341482163296387833292556556687643851737468560886980382121143997678602667409913066060285244617893090146970063329267292002848150278779691682058962558993664816010558229139554858454565211138363449553601308580498391657833957034927405160643422711241501501655757571742270751950690855836226407819140717556689529057370297332623061034330845010047723660081247303218541319717605997187060430080760750098092983872162637648922154592509744221426078114048073681386514274006451611343910469920730589706689470244302850291829964974)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2079970197102013431823213238272,493671858133208324219337674613453370904007656660679965088390715397,305893063778893483495561223,256318840042486368486103048,85080490189924980418096507144166086665,422939670965308049993724612543368651986849085099194223423289989130,36159653829664943249420,295005647204103770776639501,295010370201167567222085646,28383000850788083662305743595395279935936558293651012284849306044409485328,2387036154918913922263687665682,2505882017350193135371082405908,36749301299813494134806,257528356446190115056556055,357850307612056555664676889,10385831803406085208803622436247578,3723878398533872664338930374684,22717170344465970757331703403485214,3464771153301237276888923834650422730096942385862398098757274924128288,19797969284462789789188843412527196,25962752021863400147132925269547101,15603905025986841641469216346444168153718324521026566124258887984668323813030911449183,297422908529501671079778401,2307771719463963998839428749484,25962128094038823589387852846209197,383169562539881979214369774700025911154196340841584936,2436545286334863663240038783350,422945697007550820178199297061366843019560274183035654393853549023,3179184781248305345582339824097,1383071049058662320987088582429912394996197,422945697007550820178422402514673822481253108817649078358158252522,3723878398533602450560311925227,281709381649664939238496749,422945697007550820178243996553085577496120823071467891466110409202,307104349142302925967628793,290413232195723470900608050408917515276952161584612197710653471074030069914106,851205811389988278329111773479923993278304802007341675145045524860489476611913341088272685078338771786239]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 3864399354638769955201094775143135365542018524962774132455911946754621159835722612264994081701410996378076539040120031410009565769310965751974054449222684950551837019738415018596427915681414010828965918236944788926053941467471220228876823744296953487904172455729839526750864971786861634015705541446394672237120807010055844932889447658648848227849392206717668021600373401744965121895073541226891454323971965337236446811910909606120960900248768876891664398545446204900223771339731298549673318250629883208545956425919465177188126170768490902253462573637463775120007994949533037539097358669344991824590597682301695311132960780421308005531611805161604527062013041186675908941924537262953431145460176303180849086735538657630647146282432543545425604849478370851970178805598780346966139235044278294170995420975946221302473032942448773886824837856670594392846094202647252664716623873101177908360397423449275010632832473504755709892811327671412289804769897834759486847436898479472117776075615336906551224939229907276126992403720867886807041949719738079434845388955878605613969153693056510899820737660249880082438616122900688175898461183689812748865874350711368917335911713849838823967958029279947799273422365632301538531764190189354950170897433477813304472203200945837121793201732954308444596406808666659093551999284672522380333838747380647248451915391026370443908045226135054608056796620244933165697795874872648001472347084451545800138120973709144191978901421744049059461440005878630653683961009691440996219185422030871491197996433381101655314474335779990538118834685680295144484082967141496930431495612506688793267067529007454548311940691801581557415418392477269035064707198703547401852448943709613001716498317888124546512200435450466751327491126479285354511897721660295247580198704014627443175076483286725137982416344812738141844192096041255394056200484525476374868501351292767801992726335568245257767055299231747960827529396833966817850338055480703948223658028562464497001319069069241082168543203576888724178996238943677059930615574450257192408093242467319855170012692330465157669051068193344004349611642098377736167459514873102992085257873557205906565332064479932069381853878731407738441348742626898310554746063046916339445684344737470102983883352764584992150365921985297276397490028673487885624742919255286080505928021207495985600179218327656258058949491488119042747811912284887497790871577175559349490412778392783369415194828815117572181298931632405019326545514297901491790230158240777808970203178991393687903334451179975323454491216862776375080405567702818208809154238659410556464620160766422164267724515407277541485364940348959738268841900073748886440458897603103142933755904691059679644985567507501360587246577159229550798821169317712715982928651069164948669965033930492662930973657032039851911652042325920558257963792235767319299416430518524604758209114657564692238064413095270839980658527745055746304634315972128539728)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3464749759331266236828870547398086934360444746499498112908258291128921,51629113404242043478784087897305026435824780577350478759631460,217629079942488143663766117,2476109802076023411421133740646,33060384707474399074920,127827189972884205512127566975465098011154585405899531759920178613625464165842391753726572,4169525931606219190899060120173,1260165177169609706096111527340017896493736958324054638,3763492480380742148762907875951,20447125209837665789903279863274101,28189921856644709292662,475123491568997776618756728,23123185018779166221138430469642880,20447125243692311105699123982932614,33797822254624552360584,276871759909884328860097161,273244834714931881091111562,299847400960540079474612876,37634654943364911504013,299849023337181873363262094,3882326258719940343936451811984,32616690140372225661586,35422018535405181606558,422942885233811207772622755267421495959721563960477757760816978594,11062509097488693951017125307846814380531063460,33945143977044304173733,304682366351142062699190951,34535439789602838387368,3464721784548441132539454140652620211019461808502523895652166205872809,307104351286022947007929004,6302292200999905451243446389912356160735649229782708558510,4594082886394813103,51628377710591225456635329439600706616116392012856873576209075,3927605124642085556,37635645810052944599735,3464749760938204302039948295764873921202506035833691538252707190971064,3464772798805745573205627299900578063283623095594391122780871115840186,37340443892473248225979,27451944108493899012797,31436639006588096060096,37340461887071689808577,3464749760536592408577402295970606521818470836975023755969998923668164,3464721778320697857875748390902194707816242865769883268423825807547077,37634745028553745963718,305892030058630823977294535,28383297448057268208642854737460266901393337977442032490402729835017181896,459410703171512495842433737,308308554216915279507200714,276876482798848542256011979,302264220284781502705277644,295004614078322860752018125,3464759633764803591346028831719027070224383631704741286351447759166158,276871021877967608932833999,279289021235282238562310864,308311652477198167364377299,264782796915679820830972628,454574999820965605759785685,1267801733813949090692437678806,2436495720228649453464509323991,2169124850849731419436969728728,1881896165367509749794790808281,2812711000024906160495431031514,232515751609366795348348346959593149869125378881549591136006495928397109041883,1267792054142494204109090364127,8600633083084024112648552952437472,23041778053986333224013949181926113,1904773561196340970804077277824634610390167825880588949932904791574706812366002914,1904766324853439134204654437428759879994797245134853783163615543506115571752016611,20608176124192823071773857920719588,232514426474104413463831248147062861275046988693942317450997759503123153328869,232515420325542149200419294556745322178073391238427071774921949370369235131112,19960169089388443691848181800868585,166172891338591740477356867314714221290,85080734143368688331677951454622817003,166172810535768285987940306368754326252,85080734083947566003203784101304638189,85080734143412215417198796830121138926,169496691514600756586147933799960255215,83085512698250258351621328679371315952,232516304045701425855496849844293763759530153317591747942811494186609810512625,70456386216586847059251190246918003442,696981374102783355927101626057038639700723,127827554238110219836215090377607137911936891702844860914061792233658483957139702469794548,305890702577699229794441973,23041728506159402204740819974920950,307100217017453055457532663,37339633152170874706682,276871612173769171545463547,15603905024176706702282356094026371629054043708471868628607335765377432232082646407940,5709671416650406791040807536877792238129650438,232514095230736146781575255295854495527897077190424054293482489182463690971913,3464769506993014774124155708136377959637287052090401405622574268717835,3464769504380833113064494899049888359108870696092874445991233322916621,2971255582984216922732543417102,232514647329994092780150770738899593159399300866426978863861586784064650517266,1743228743095197694121862142740,304674690433802031716014869,3464730012874843880274006583434994470389437826058743126594068885183254,28383000827751019859835799596103492705636324986164377204443577361636432663,304675871025422751274801944,307092543171918399801236249,422945496802372276862977562493808963288203895439625546966208781083,430393531643407235837729565,305894243703966059134753566,305894244640800547561446176,19797890041790804217986280237177635,2476177510334213606610425715493,232514868320686801664279124362773460759057512668169769101510968007517973420840,296213834703536110908840746,422945697375388661005604953701083092994275977815716877648278756141,232516745528293262431830497196332919644938277216304880551477780977734332095279,2525695107773648283055474547505,308311653576219420471171891,1399410589795486789484453142734697555499830,1842265156787323341012868406071,285340734711847580704873272,232515309897620347610398286848803769572767441346743255180845924604226988579643,23041778062448813961316353404705596,217632032502421442363267901,2436525943521749829174854392638,276871169560024181851691839,24339485790008722218605243905121088,305885389230764286928853826,232516303910898401510629074309022900709668973475585787328630974666225071594307,295005647258153567937764164,160191284663678515975019082395018632006,37272306354354142867972021413906551431710042626888,270826097595949486737201994,2386996251363792715008245799755,2387033729982698209564119112524,163513705120849009428325977458597370701,760343313274340527605250341867306820090105856175119185,2047307549851606683903408744211858228288339,299840167746955438483348308,23319278795876943829846,33059411971728812841817,307103760557867024074709851,25680461966938727553885,22433835080338885352287,290175255597014609049983840,3179155757435102593695609920354,28383000808003157145975237981814961669171299773956219930846496626932882276,3179184777706134175465432161125,1904773560975417635178140154587000087758935921322677632826829077437579247374736230,307092838896418472949947240,270825949751560991858006890,23319422911065019685740,290167876593017188353612653,163512407106055497606972960848680131438,308312981777786339131890543,232515420487370948832136237298932934353315119170746603875801997196543596075896,291385954105731089848114043,2832519253416520878227651763069,2971186667866800910915966475136,28383337874810419378040522424077118724020618582372885525652151398055189377,2069076316738061166547399852491743299541890,2466199027616472814692344634243,232516304045699780551806847027618607007942005860986856053829646575086276090757,5442013456989499872499655902723015591716494214,1053714924651991962367140609291533174364189976364358537,299847992103141523242326922,213351478877943934578174558548930468753,275666523384999464892767123,276871759909884336914471828,301050276284162521898818453,2416716485631804297076852038550,422939670965385872398284519792697253156680151381610339865977592727,2525699947904541684425098730392,1388518230497150359338124037827282993126297,2525699947904559663630645042074,1904773560312418623448361442699176260070853883485023888056759963381880862947580830,20852535613445499322469366597262255,3763488853161210035821708483505,4278471909355921905637561998259,98525420468,276871169560024183193869237,28383337874810419991065684842610725539037326121990418794269193475258751929,2525699946428766116524559080379,20284846164652564932834603175615422,28558900518836120726630940724337600,232516083122423398403300151710248146501522243808801822442848124955892323883969,308312981777777543038868418,168167626213910435128985185269029706692,253902021709162212166835141,307093872184388361979370439,36601078573765005450185,217627899927345770741668810,275668145617477685215927243,299849025048558527857073100,301050571432061099081243597,301049538324314381729176526,295011698492852656839760847,284129004662733820374686672,388082750513678801395588050,3723878398533872686337485446101,1904769038509566904334789626975860274240321653345513993481690613657649313825594328,3119687488328099291270843735001,232516303910895109496932951955375773086551039055858608408196213877353627950044,34683914569881133915101,19148912316906225125729595191335904,1611772690796739544946032941668494523767786,295010370147117773816503276,25962128096456822802554302876916718,2198841455831238706829390715888,270822702007711306288634865,1904777180140908802998055676399934966375547189992703211442941886901764568757738483,3464771155711570783492544748206468490402801846247684015955000588934133,162184315182736186896179137331231529974,25962128094038823589385652212341751,3723878398533530359980925164536,310731275093833724735396858,3109849250008075445639591140347,128627310138254399668458335252754284172585120603132,232514647383923864364786007064757811738487862502414508139510930719185577090046,3464769507595739140365642458801280586863149619237537558707351476673535]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 21592644882472677105529247138387834020810609689201769293927984855942125678155344614856329580476843162270105373815993063966965675966794707280180338394273771444823366947638167848641163466257485321681105595899231956867044652266548855723475741102434175020141250986224145872883074182837104166546600648006348170500311217660029462852945649533368107718222739236079315202068704406710544890071041246358587602173351968396722108718779795576028401819508158050746521588448640633037250645606842441042496911081079310786560581470269298339204004704577157073289715799395003042353339270124059804085349191339453219777115201311447212266440533843695592138069329679768843097507345048758407423674244374699153712382920322974234605782817331761524425423192228664576907959240342436632889318279826058497494822953229677886954676155971533947983891636606433439925690438591594495006468757384842353954387933669850038724833933165706855392061516496661081169252476891116401735480140623955545322186919075422787379917820221962641954994391200605684553972847031845890252736664634203962201829028126157498208639368711237923481285093985432776184674668036545977063850415920275970728751355544860857973858847854359488845074284483968967185784907571064259513329465679417158697759523680948867237422434839426960611430280998910602417305304410760422804032598016848246887375873230264935458619102314999700213573410552490181979876230102158737616865354605349198759792226626136058453318825871383470303580562087440155064325112570232416435395110098736495119997453926518529362355239377387120684208103227481976396599851159095915546854980772144224097271696618219129932605658326688022664995899209298802911382443354648238168598161419809272659076898546440770461529914906097275071892124665764156544210535672817238065826402180585828859816870286501673056564085996660197871957670601068747886629054698826700658877813950937716015325327930830110722497598066546132486110761426798549407383185863659140400389375419894236894839761911933643504512288137284484694706609673049559640816160024664298587656150572948320958127871110434664195535607256018035266610481408525314885654236505496524343546135393575396040395789977504571210154337661552228535767330015452140564020944680417288881499482295834025118851678298553787395792486056020492753081988515497200857579625194412556149009124838877071311011272463511432419996172890276290162996094374676706953753923013107375877791162384530434911073832376354878343977179263467514852749719827525294769187620996411253878916490207777209146687748075464525921632237909154720779292157270615415126893380776578442490710556676224359379759155476050607860333206510912957521973704918795923807460773548661464747964392085615806578150865614854355978232157652288523879908034189691476020101850469535047436711200026767713067761942522836599934375036150661061366480012399712150609235897427734553236413031256991034598572800547434944327639944002218726406957321607177182596859090642458333834423836965807147862064030671874557459743556191015522535778397384397416525277104358004536362023766986669195387942603840821340354947398582525447363568385237628323227987212485410033678251149751183814976627747417582068632296546488420598407051654401356650688650649805179348113615572329478765746090494230158136881511162036673327954660119821696065103062032567862607969831530356403379495822834627036508785204685810947588737555712249092575097774025598954368629143745147499309404146774537964908331893991002179516828032498765525476986278055322091314966264180663121225078258544912352196273903061459739579545789979076506311355829741052289837647498258587065885972828559084538317367852158807315696520730249454135669341307470007653153953906214382608954344042756588423641586333981540003186298272602605741322969413156004341159654834812110656)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2505875980691043282784682941441,2436495720228649482054496197634,284124281611710407660215300,2456268905473147156973986552837,1350402613011954167762217370892359016160263,51628377513017027053084290933403467778962242519525851062737928,143603999670449009949347989514312622598891608611849,146527002945110815785755359179745188638203473697802,144700125898447187138406834954929948341348915387403,147988504582441718704365125828541585135574763609100,142142498033118107031550386497676453056951033437197,143603999670449009949754071330392736076606965980174,145065501307779912867551674347028905618547541154831,46493628113746701467905650597097501122513820915727181094487755585101175825,143603999670449011004498811187192055526768151272466,51628377513017027231512030593455911526568071402371532296690707,143603999670449009949754071330835331833586428845076,51628377513017027231577372784084131571515776638602889178323989,149212574642586067046528034037424588288966133194131525461548602769544576648518902439091222,2786653348948533276439199923658535679537882500583946273422644650614743296695802906,422939668586674400293238867572518820637021403868543721162808695835,3464721765061717898191216319268134874748312398102965250067777678613532,2387033736918908172859996249117,2416720116099134412850043919391,295009779797226828402891808,165508845783010271029999256279255358498,11107110622448441762810362592906628391737498659,2505874770141603944893063765030,127826400674700318889932455006752563853438678193317307550576180261744401976350065094990888,290168910709783553533025322,299840317266700586930936876,25962752060549764244564007510252948,1904777180140773950600940152343144502266291478513268322618783712266915508355243449,37634654943360616013248,1383008570717906461062566320103095473708484,1904777180582647529133493023370378292776352963943516991418234068751030722956795376,1882534243498897215236778329561526723472983789798482288566995334584326239422422525,1383075706792987055317001107186945408769535]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 189874719191807775159290612923392781957238318209891292279308609991485030793381410469341337913944863229874504773684784747469494476715173369481430204433018550917173991463414154970831635081777249492634647348808945060344535890052530141216161128643758775913670676920661129141484097511783937924430805243406342767301968376002270292817621271282021278157229058283651625143349787235814539051838642643868449070181671869482969541694051708962480987130117808139229684223688754460108823134541350960372165403593009730389513077906018699663625342114850519308897780109641464593147784405746486392184019845035914084652597169712874620533890093127133919081123020941223522831113595673806918261366023595118424901492297547102710620866716292087488925196626067080352197856204771531167709180209528857667889200247970026669438895823127521464071507703522684531115352806983944057296213313261955920317414971759298354339028984886508162920816497543979204363284097819855349053650648534693979489809573357180499095287365574710816415098271230836830256259047433529887199585409312532253732550919625802478389830915582217300783676415975055953802632240352514326146748036337697861029951930365477226499129018520609345228167563770453179794931651515492294078219101833558771037575758189028118874782922722858319923457310737993788822891933691999070268319329461563499065313970419121008560231211921545395907633892267591919506995223755254417096083966895949289864365354657344726851692603432471032765356367221844500600357663717355271547001673555583232191799759032693074094457397770332157407996821665489154739446212312286047792892178233193181757831987628145680425041594815392965537731311060594549275300148321737622451240129634209584549517114963814770967954003989215064261187008399423977809539193606646715558262913632046718499368215044987742741729983420017662872137141664538016638780910184462338010073735167108612031472223652163274939784055883267736327543979513435273523630068791660108291320538388903717739207869882084774916675291636556504461376412670990842774529056250790727276572050433123860888716146536801431687219373904783483783013993614711537603183919858303189152349501205872809156661141028773747838617779618529555890978691837022459011452043312426734331133989596568104350340603652558091087601826220571284748263127774775191069394527904285533382409368795120384230616121019211511037424383808694037668975149838017186505686064807425264937736081836949080070816066821034483155536003214079174659140276445311907905753031404111600468005045106106046459650517111111881734081933292215417590540542257701517042115787959188027736909145527655058241808205348953781404457793353842200684889562309688968952245393381640913653356218592273069505665278496863907200176054347494462245438391281881133638633332951647604520233597933759373870473991803882815878053003108294649666643311578380623432589801963352246637043796760293182819024284840417183445918274702981303861140731263755849437071064922386830606479584581152530)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [422939668586635485618866511321788423103917631867733640054592183888,20528254813193571655029782520045142,227304768017763045266857573,1904778988066601619354816473182123076596756190109331141094662008760337476248051303,1904766324853425660813338748138631534724890705697565854238544505598172539609063016,2416686261453242200233012403819,51629088920236003743927961015178643372935921906024717208165996,33059159596418252840559,664292329748109851069134687919590429302384,2466271563903627561578576092785,411052931922660649335398002,1822468994720084232015351914100,28558900518836120564490359022722678,3109834742898240070093789535863,26043881727983313431868122499686011,696978713618243764616192982409994602061436,162184315222353895374032518914072780413,232515420325578351304992097868607851252814968970749348830005953843346715614847,18012919148377662056769283984924288,25962752021863400147132920974188162,5709655073123041011194576762293204539349114499,27156904261108635737733,28383418767817471082093056436524419769145393697942879409476045122973900422,19148892559434359068941996992372359,37635321559668350361224,232514868253286933991771981126510735378293297875600280477529306369961185156745,308310915688428876219195018,299846661991678889352404619,257528946742000473761554060,3763492480381300654490329718413,2337507670653596743769121791630,31436566948994058133137,232516303910895109496932889095824128603195492667180257902869533758325324160659,3179184781838457049551477841560,252580904543996712395385896879654739612,696981372966780199252088483218218273382046,3763488853161210035821440048799,1904773562742264734513727297668234653108825289448684811951770984765134372720254627,308312833789489389597859492,37635645818847963881128,422939668586662430229587544394155669586235962033556993785316187819,3179136414621700494063994937004,33059303885337755950770,22717170333583424789534391629160118,257527913670236370182446775,17708191077609852644964803997746296726829014713,15603949494672678874125658637908968499755970791608272259890813058271823803015368711868,28383000702679414842253465760121149747441428409463327535219292841923780303,5709671416650406830660932685166198241970921170,696967412583883564673603673563082477543124,78950149766434137477823218617540680766042214050428234268319510,270825949157147413696126744,28383418780978493747099203099601886705159475569314842870410679582744026909,20690514090019536445891755096973087,304671740017608549830270752,15603905024176706661834206561326296160220497991589745404644292637193538059055202737956,1904750941136268367335301517253856373667119411587429328075674664816974254807359269,1339504276001264583296413718627334721576743,28383000829396524417162991948964969271199098028745953733852384213672566568,232514868293735083725363885936822389291217667877918108122711595110107857198892,36749301304219057397549,422939668586674400293238867579830142600542760518594341191096147762,307103758792315214134288179,3367452019278331567207791337268,307089591692866605198647093,275657519914511885409754934,20122260003954167528436735651094328,28558900523671824005078462306885433,301050276284162521898295107,297422908529473087269969732,20121943073167861416947005238058821,31436548934595548847943,422942885160251421811060100949939668143397890483150489471465463625,1355844474454938573712971637449622610779984,159522207951328068505512038824295046998,127826400600564431767916473503264125300352325625022979393371568228373715063571725574643548,422941880529689721688993163599745387930584020048992472362375880541,575681664843894926572391830530416084464169653559611108672346733042696875383886265185910257153218205097828,70273907714171792145380780254007288173187533600886455444453517525517515941632050211696726447039094638,85080734143368687593267697176254226287,634614710224905420788098506061371088824765973189795698,745385576194847825272360970181831409308952672137322355,11106990803175119096727528537494828058008985465,575681664843894926571299034814376844745835095508466267477274771753190295839298208241718706661920856776581,70273740819811266635612901067871925077815719471908829726949366537576512742430951057387122339196346278,38633397601750986921910797805943503001329284924635030162668736793449324959332708507614840449772639286369299898288,1047160339650635134480390901383068689084454394761564959806155629096926510209487302749309542353,28383337879746933050004142012043663603259553123084962122870025167142035411,6228816243121226863909629223116287410403103902066188361690,754357002568083598403812887671411274435033362631892960,70273740860554970101721083322455620382280556069120222069507801184270030891733668823142698748916703231]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 237859072653916643367823480203317230926546951729371914170744375305023126012961420698706572280653307287288148082052318967143461796117368657885865732519179103881622356150073713740618288617169080696232553318561627428486139553761771660635845234423545016662076581438670804984839665955291094062777153561396637829638179420900163887598526402893891560629304333822096539368574344738941358704530949418902353269779186851887535310133472542648884335070071868607917197503906629602234838332630637731250942423203943387127373936029830799160572816198464208011428464671473312287280394021958072588772823527834214936927063877045844347607493068702246597675822546155557580343867248831052950246096141670252793102184705353264965767368503636180520755147790982392395603815878035084666865726683140131218574349156874071736189190870354935838674497028037067892910243924920112352124651946516561146006186342117198519457760525693569900196503826615579746459530936730271109191816253600839890865471345431221329544691926610049158767791005561001852416776664342207630512884851511594678735076091256444072976652163275678852554928783013752509944471231210312507198386637522229025676023844482014342101645222617285009267937455857046724334796453419557967378074932629638242032248026351720865887397114220274268075901630954169038937487475974366573010994047092727426489123460549221842262746714939712207401877339911458064194844827768916899064405970005249812178215614930403851031084719558155083824722776803226169364622562668255914308475574023646599233385452770418112223146201282055191879858409939314175597072624556953475812580118607850526453257884069743459163397659005058450265353440472546990586940747471105337281581742334388433861155008661677392840137081323282627511529509283387540923217538335910885538566259602153202655759810305157957757131774785866374001017039158156640847710355554353436201074226936383557144799324315014306936936256389045045785172578461351764058438782232884349508496402030252535844430347226074979469746339335690536487493171458550836107422419586122067157501353392505227280605192690032457441588813057427870691022436860065242727391727033600465560495260344633187889053425079346354458944762412552621934421323822353840148630516874229169119080181846429528879393912263307080848199348346182631704987562108587539594410293503262460562882004527312783687442914197943147057894126514690384839590899218373684104337149277894119739256234878166467903336266043204068309537809048936417586761633150801689322173789346523297442952671269136790777976347589664804095497114596544059818946399666789999531432212805609483162345721494999266659798009608781343095369086207182198159928714261003927608811467071385401809171194029908524773686408132728467028521743351950972100615465921977048046204347648717507386235282064458835714120627953437632271608598138815834323839672854982888085844690007509134731349557856043979675955621778739274139999956551801834436302675464975819815672754339661572800796118750631950063884541656731664646611299487329760665014863019250724730653645108168956807855220686540000501345348425848097806713769328368279648060073451929479174216319840256517532608373311558156349356761081293800854067846780597981248)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [252571494337902819915676777259990655071,4715990916815194750091084015318156538698603910445069782849058133322931739648291861074436438857593589511135345,307092838319823579690934386,51628917244805870110672466725365204875006563526510045561790587,127826400674700320435923636687838852238824722361853069887688753709234558469468679870259325,2069085620035521689013123359119278649286833,4107749086650343603,1904773560975417635178140154575026370085888695248380655064378440092402936997388482,304685907117057158765912410,422942081396894364209542775986694826927167051221106882293047140701,232516303910886875545633955313020309254090162824153838164163659902306122375584,575678930112882987202629447177807540970502881375686153543350230102788696477967676278428832383423306703268,93912720993803487745905039898092398403014217343425,93912720993803487745905039898092398403014217343445,232516303910886875545633946333554249493022633380714225955320787136256578331127,3464721778320697866857407149161389804063370437054004513997419818426872,575682485129698907648920451532643805630233755707322055772452647062376787603601860690984330086433810194943]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1699585484651437908017067459037100771361645833920832238705893311787608651446174784490763657304529344125948863734114123976600030551322057769434113629427104855498380817333977824894711449427120632818959722909002103250872019393720407117470351088405959320155106245762431472649420118951634062142320355956331972164952568805241958755594485623922176196272504793802826925799196786223140066289989457095832629262195643773642197911791839438112751156844895766207131159678935022523787228523433054229104524446648552961420205669461150523050603788808233646013301598123012019324731362459526052682588524577106108423000133932970384657798945828208337188936707003512709602173211636413851507913635564903040160873213789328693986714599986115086289478799191062506086405174529667602949439365705036359228308419338920475199430498272677152128219651278610257915831546586665225752365230999157910126597075566267840071237179748356823795714861662808286156632684898320436204789285057753565115756238727614362350622915982877585569864011714626396077942072460874749620984325987964619392472390079100642678144458420137867026116092727177089187899416156679751246041012240708334834236135210494018063558975788917146988634552340478100418168965089007627745940341512418342679631406862811283373997435065278339730466416054698293255723090000960646144792717024213625633366896657607536186322519344805076991257257926465915070442119131805147067033442842914912102042230071639475109960984777280018535837471727202602278831254484841204781177079665907072313740601183116601154199704637117622822289967369768887433533227913918452075401079062761893953198660059182850700736202048107711410615818534699636965551807864550444717480490796877386947638485385253781975845312603701380188038899872714421745126018877890337835006344964615247794997325247460000633376631411077120004822269344017537655220852224263399565797371595081421191884877399883193223329474935140318655289402232023066076383837826217936272527808390471307797015544715714691436046140775802923600404409726460636177902439513698035519389413207722420380031127118031829976333842279610571765464932543289598340095998705064173898188840775538187077882661589036548928217582814028239826513015211089732502382200788372763885370602285557880763774968727061696084133285407685310101139070078151218250478435409451821789621014252431171346654867767995590286703678326075963529919118272418321497521514600417806760517217099269181025371964209735728807916141485090333315307062937616650152570168833515593171299124233479978924454066430677508016108435593522912389939605456038029250732545631681649292093122143824379481274637304445357413555755073177070324416924709099947597576334336663542278246385660612995843889163561454849016452522335938146327393510935304043010441163067628533273441462456374639890510310013492885836354046429032384992612269474070991176535645864)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [33650104057087244509960,210375525024782773476139788,33945143970446965908254,252573928226992393678359785033706677023,51628917244805870155420973062560557767747102491676221421560636,28383405259861118265877791435775773042750397811177582244361751413119689586,422944692965551213175120085657293551951325727961518495113405178743,252573441568105699873661650736127026041,232515420487362720304768160306625401627293125313910170598717153074252981642106,422945697301828875044042299383601265177952304338389609358927242108,30831718941419152816609086880490366,22716853391916786698027702912459666,1904761800178355447001923980706865591177882579171845494032658012240157191340729271,256317953139404413196346296,287123632921345231827787419304745280443,102809362426748410468322283916180969705459644233417401920549818834545609133208376889031596801791009736,528258591375993215015010170237380715225047803706758171354224042966,81852120906233224685763426761487988402652229575643,19428593684057469064641622398311219556350870514298937706090213005315868306010125804540,1137536425382199179699175332720477405885365977594373119]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 709102290627012538419432960046418169968329547104644106881979528454103981145150665670611086591125275751908799573485235254656817660558694990486674220869308982471766537850607154885597392432735878259814432126911894891156481989277684776425667215177798244919690200710077710395764077396889001285038334725705915125116837418272075599649634329999832952575145169473028611337268704764846540644532431483676018529231062038995333102639455985415650982754273885818440978516982573299453808253425666646707452885642834257873595891891160643080533651711916826841873090064780217353323403977043920310602207580969473087291410447964568735380821930922619577219997442312062516114115268298435294669195242348513659434204772692525445507940216496952142289764777014406607134119524310952559785080742710025482051264239466180097348832721213149799949444125660119910946551321872857741466265454430137402062846575663862978561250723484716208901565131936067089987706099591865373073060021489625393942128226146873461969439521096523015807254298027506182638603560285120799381539289972883947338661417283536185389532596030764011277226822340935789530171624452988140543252385287212528303957665433372355437112677124379450823170651512277064531890217680710544930060127460562521313459222323732667161837874261547274962080307403372818502838882135112938156000210934509299453908469071983749465806421894586328648964269206078727331310852901584517667799195880340155634082297195563332519023220369366337301866830956021311088007447054538303452378743394002514261253644880964945100841769630608168353514620516128225645681361984806614772333112093751133417863715240025999451049864262568157451131061893807787923696304558337770309912523664674908668679677221624297125259225559332184681776034459607064358020846008881758777350762540203425533972500975694194138691802827581782024143926260001116209477125622065113351448398042310474270549215670354673279553985160239958421212198863400848780382383758554197008218146989778317576394796073230182449173750890067381895717596014565295384775386483301989040922542784595690191655445781059462726832268389150640410890287814786465229168847857527349736589293312075925055070480730145831226152561127825291920384551786867844800606421234697303318758780092115596535420831161917823397079632406816671712927906346073858107723281475293825183077262269545597689257295854469034280730654162857067490357522227921831613243071644772349900951230300427597354079237846913890785721711174026867084468373010881180442451555087467889796288876563834537438667790582613196696560444607044455052773650133874508145396518454503136357878314809873094844460619174633523662620045283448775133253451438883242872516700945831959397272584842656332720081297404555831026204443809400736448446765010616669385918914573599582754450667932826583988175075063851072601770844100692868600686000214540407033811980750137684085691054088062923040068368564655533718323649858422521835395844566649)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [22828264234586384600589925774463595733557780668472372235146451025050267688375125484562,696981373615767788967370575634326090687514,257528356446190115055903788,302259054529800367040472109,297423793973223808626893870,20122586822542685313593388487681072,72450228210301701258760147431847207989,1350403942564537838235371818403174439134267,20446778552776890976761374972978512,51628672045519331568547702146813333365132696682253025647961455,28383310928030200000396860219794710340705129012763713914724949316168754544,307100217017585012958995825,459410260377588336681723250,31436512846421143692659,28383135660394446759458893774278311454936703271541207219977580146659861876,696981374021465522821229679394197735482742,51629088884311197372106369108543417421145148070617153352410487,51629088935201780510196406897584376059950660027301466448242040,51629088899283916271152136779810617611115288536237268272063865,51629088917242848390674271838697496835532974281769367360152954,37340155633507915408763,37339507038185021810044,37339525052583531095421,27747164064665387050366,34831578539479455081855,151133585719689195734476160,264782354121709476276446593,259946208121448173377922434,301049538270257989645084035,3464762924171193846565635356758558733274748465638003554557333756355972,28383162628575065184542478164857267502232987389350123658758182162723153285,20528254813192389117836432556467590,285340291827831633759872391,28383337879747938171012315563455093823632181089494163871812409138841822600,425564321925098646422988169,232515420514335831008475386607251904257570651625584994134749578221889260529034,28383108700452198909156092195283652754046608320542180526451355292317689227,3464771149885390413308217820782286291705615553288500594410875750622604,232515420392994677438257176883137489162177911268854589601146446156783562958221,10385802025136883935279261779666318,10385831759876785952599403114964367,10142413177599551355144972179088784,28383337874811424498982847288467862673871983514457400627983320477791593873,1904773561638093185148406927551460192906057084880682524090084736181118359797933458,20203696703488673520364641367893395,1904773561638052736998874227475991359360340202757458561046956552286945332354262420,51628377513017027053084290932835500867177445296354204108236181,35049241881443711800614141754647958,9817716331555491848114816317957527,51628377513021777780975496029475182615150290986108119953909146,680645826567266807663659079811692598666651,658865096222756314784053004264524372419997,3464721765061938607483212123064461613011964942810189432398037301536160,128627310138182612593645093906624390137673543361953,3464762924773967288592890030984817489573641598067450139462444910552483,20447125243677552503372092449531301,28383337859998668822359769136629531467118256747372072361085356676718962087,1350402613011954144788198372654420740842920,422939668635717255506716158391850437930843656067895584841298814378,2466237717670549623838492698028,81853548186593037870064481060550849173017295070637,1904773562742534380060954798847924396786513569818908858023757192971976867528484270,1372184677047283867656652486919145144264111,308311063262366074879845809,307100217071630416103646642,2545513032424336043826134099379,232516966640323830060167697280292998752734883903665862133209090943397259027894,232516966545957432094852186594954735406536456860073825540929788774543944066489,3723985993964926137242087630266,3464743177313036972956789400384304525426341741539672665500899924157885,270825063713431874027038142,20852783340498275064686309718926784,15603905021462939930868058270143434579951486870912414499233718594903981067292145264076,232514647329971055716274708079479392748468990447926603394602342905821495469522,310731423892980938812859859,3464771154908273439775740970408972795662848005243598264800411864671722,1904778086202263569470778832032737254693286286883368709244577775094814057578800623,1904778086202034357266154362952292033132891077476497633617190289611343129880733183]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 95959689522956379227713757495173841243332032727365346005115833468925353304142766447841830944508576756591498864270774827499945419757920740394897648808047334585611324043575494731748530153971917584200251760515749207509686337898305130559991067760061534415814081601489506792947088743237726773979719617303859968091441055525410566497862321240857892828932609026559552596149101507593102446789780082698763700647077816448774341503326930497089413665053690246846962315043164984005363302464903689591820515993831349726326026423710830922656896559644273923053110190448892568555482227467389354068604860232113722198841715045817933145278244347560333703872889992487527939105815917925759471616095801275193330728271418243635384941733930143215200142838673992334178375629766774990138883157966242806385889176920459775462523584273228330056387767816972921557799888420049121944684480718719582807905158635896743426174282117119666993677783504106112924364126815025706865744332852230379626666949727484083805162818131516404784046097995821929376151746731892327541170340856748829153982154942866913577673693928099589172480617161156276747030505957387578374696115710676642150025442401575898261898795650767423281485694589108302508084918192494926797879340565339347528856723936681480722238746888398250765955921812971268413070161625712105567992030566271444697272637031085758885516739171496959635722980696033947029720703654695542432381001910612201604535724080054116465086836367503381423023905437567699501877344773310622452713752435525627163867835090954932709451182504947233674635429511206806128817737132386242566550063180580392721364740504895839890329761809860458667184429654949721477698774109729163314056011323925113210876732144555649359336224036014606647778094397172658946953764523233291500389562906656291905872467148583259983327025276461849906611290962860906691206982368608440721087312031115667188603685569771181902376264074367548069313212022800420474541119020426595060188316708194228156563572236076703875199535039941671341490607717029177294558582740769323515394684004356717531960452921448137533448162066633037690890358938836483316489344591192503143654422851832767189105467943113067418282670599910236484933911237959217755051417817759719079650273258761878407348376531262875059669035298921720055908868492832241166194921889622665583813768015043624652226125048802463712878588053908407762042384792803260663781302937889428489382799674782819796966855223606049234374174187183733149884251168511531259935512756517499797998085134957201998297085482288629713419961868365075843767352752846649356629739623516887447893605217739225607238171672888417988451845530914872635644380469977131868072052977798134252487231634236364219238685780750957160055179004913347990922319480350170946327463957592337209604973512484974144895916725341706098481015906489595729457086910439648931333390874560299790396608540707140874564715883344101845725990690391520205661425928218504036320408017503462712391330876921735353051023583646376010478970902301745841848884887997082560447725962669483879585690786983933715857247574361838442783003237615430659655029886346860488095977997848539184032743591083253388)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [4468072241212073505,301058835699517911549027961,15603905025986841493187864172558328077007586573236040068749610924829541587097706473083,2476177510334555939558418130623,308312391463996776758847168,28558900523671824005096063351301865,290163449374439498061227754,264781763735840319162918681,307103760557867024076678959,422944491803960752694956088929833338799873419010278736978097645505,3464748112821587916431666668471615109451778780294249536114201979693033,3464771149885390413313333210328290055551592944947397286885542436186091,232516856225862252132663434638507350983156174441327910595692256424162302535679]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1541895258999653481641850673527027413932098190572511198480533953004611413516049016706313361702189654868854003257255279388798442674664532560929846138016715767571878836613982393076758911994420038099211153220653287709755127280189948876854610123550744902311233425771178285062532606257132193588561624463333468958919828741178520131676535103115749665820166894478025072055509050994813178955269759337525117727383521614233261447457387728043892988560566681437569310498744335393513999957847218011302924825951907948772052131281641944093517600717909832498820386595241466622644383287027438811167166913277058592772663548855242299223657009464128083563541788775894162043389300584994297002095667283784214939051133080882952491806685444051915624461047771727674436315019898429169044726178874831562462523155721890938733212213892817233344590475248235229517191564599120170183355401759541871667126860688147030912513180963573937637319053931550280497161385078728898402296523298949873518048333747996225225135109069097700994065220229330319050446690717435402232380509818139619957755734051455075540789151545137656705853370321243192578885203680543732491910589564081013224783144563014823923963284371219311884031411059257691726062095169459851597486862839669348353034803252873402182107309406099406898933815605856287698997277530438666439811807479298936831957284415421389303516463444411436854468564022582794373918991964829549768613830657409263942676346271408903737894483269646768361029708538930969555290147707632838586792961827334146022787105709212046828466845059076217017240739353095722606516938718302877435266821595061824550850630134055262843920336058003457606115494236059558274809431290052189032877624279552089408262106996713931256278024567849680398694249308552836738408700666471783048593323205949937012647723471567400793552945938026008144064764371471821689607596588917670367893959085209018141117597083264056933556746477196742420540611313006039584777184984703150083102596915873499040864984853499941233611007708646011826200013692186502853622191850246745076231937419588800534335523044063279806597399152000955019825491548651065109801500813961432090618496410064028881571145422304417335873260006714932059323382712957168316778419749119602526791804077044662175055890151390032886062246203747381994179250335312301412360613558003664210417383425326456630534519780046598135668303367109953494996479579863665246315166862365505499736643548351511187907081566983674333712844433730540441215898469941907129307352507289119276006880665580399479291385811029964421399189768990472899308448377743343574242619482699650167314426633596481757487118858773109837300877070671888086694210295706389047831770634214931551630173799947397884381172017334070171517129172613107624380421029149959748648811199589740015879837356947195005866032487958244784150782896600165660028138938172147712689733176136861820466818052619095911339853)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [232514647329971055716446368540548550046634963502899620964583434458593191962637,4129922732009629100674005248014,3109852884902137712962876286999,51629088884315947252427694543027579396851475990431035133175834,422945496140238414564235190802569922797121097370113118226126645373,6302292200999905418578334954607262992621403325859504236672,3464748115835626709144124371426106112407135769546985378525998889216129,20446778557612594255219891671804035,17769500489930573759258854502377605,1285060426521840917223159052494453521688715,1047153874327204320515192732016996825227943837912826980873119851125697512627541952171661502607,422942282264227726296242969633729905267803954171601138285313697936,307100955878227854523050131,1904773561196340970804077277824634611148393165289086128314950958652365224130029716,276871759909884330202278038,295005647204103772118821020,252573441568004149662038090118461302945,307103759260823715799410851,276875449258699078823487652,1904766323859439373976116604840346787540692434398997477072832025245678292060514471,8632032662754470944419705973442572006786995300586167904426,259947093583189105867466928,251482546468226288100485298,299839283870510164278192308,70455412472758985807693058785398696120,1904774467699313143664088683317350503342523928029414393148539381423036755077933245,1904773561638052736998874227475991360118603653127978349774330207820952563115534528,15603905016938928021494777671483321222091288899645438502508503622424685185586804205761,307098446130153936842041538,252573928226992393678359754247381100739,2525699947904505627032187021508,9342835202959330963773665225839010761128579193499106060511,1742405908783489147590041849003479107807460,273244834823031467629717734,299847252377682207286143207,2476109802076023393826263345384,257528946796050266359769327,51628377513017026517822848695906669566918053343251628755658993,28558900523671824005089457423034611,2525695110135119783458046683380,301050276302181319259105527,2386991415660262021921964730618,165507384894864844945265952432606914816,257528356446190116398082305,183777976041308259002788098,2545513033014703918377827084547,1047159842631029700904121502925563570867903571201952480209103211565764084878438228141062138120,290164629966060217620015371,15603867952610777341226602600069430647846706866257229352376990470445136104071185213709,167502525002367305317672434099403532561,3464769504380833104083932668448428598166108372282627886348239150950674,304671740017731695132584220,37634672962157171812642,36599511303498198395175,299839282303239898814261544,1904769037184215873515692969295654159344719655878627032401569357039052872200661299,222469359995293901565765940,6302292200999905342353088488295511260016720454187859487036,1904778991159015348446284389335716634899488800203634525960766898214992650603243837,1904759990927122888429128651084173721803643994977396936391744799745668401891027263,28383405259861118363972479866351749107083058600093299493521785726058801472,307093872112330767941445954,28383418776045395774894558071156332638302749805481559077269462665319590212,696981372398872730349841765408486441134406,232516855888782281637662555066249788734031326207464859876077153894304362441031,1742414548764976425054708362154216438802760,1904778988066601619354816473173143610536995122579887701482453165887571426704009548,37339579102378276301134,304684726615631593969068367,304675872952972190299072848,23041778053987071111786897221495122,2416744297419774144186211936597,22828264234586384600589925774561684430562795868921072409999282812129922219549839796567,2069085621009077349988403161043228683053400,3723878398533872699523302992217,299847254161309967449893211,304682957223349409549298013,11374741344233143026665970424520516869722548576,232514095230736146781477148636264141989770491518451016131978997992043611859297,2327604149306007803070068762978,2466271563903735654562407262563,343786147923985134578568621196613098774248667053936809885681317684504323893605,20528274684314352480884928457845095,1248237134634422986617246273458348852524935666635155819,301049243176385011509766509,6302385010010440304741216033553454000556257340604761450865,167502525319324692124102191981284436340,20852803126980523401078909984090488,1350403942564537838235371818387785034738041,168167626293144642125350187736642234746,297423793991242609478183291,3723878398533656513543022619005,232515420514314433020791448946555479001125567733300670838507855902752671443328,31583672463447324010881,1361292982525135343816984098966796717664700,696981373615817341632513648589788972853693,207956492793932798521289156,1361292982525184873510027553890273642752491,166173459780901520631125590891297843692,3464772795389947734522299082283112996151272485291004277481325489727981,4715990918182493516664008293223248166398281216461668313115303522869592399936719465274596890123337041863158271]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 593139263589648200671744912565290477283471266794169537456118062121670763172214743681809250602745026307806511625437912192568983319586603273893216474846343492765926984282198009452408342191332426430512000823164701902407873871142638192668665042273851095418477065137967624093010714840746432665507944206347046580132026191863447282766354669977289480528529903301179948878093331761861123637095495265547161622386724130494442008392459877108011125397806636758100383086547028808815049790729858405634284085034869835524516906595481806962299642934463321716536980335989339553658937347885171817728671512362810015857024788492345993383364961995745139164312471815508624183918863946038616207147847707739166240958424346063776425353482082166126858066278041285158171830961286703936872288118150463670919753530169212026907751012270755700932705741480324250640036289588162135996356392897308147306975100264674057520262773058328430077835987973176983824128848488941293534454203870119296493862173454441859899477844673324447737238054581698537584226942665751325234331197652839063718353259112677153225926363372746697431511171275838728731885225476153573217749713924766081728212917017621608535241941502202679306974923463160695223944587326182598147467052948518358643833496511835555730109814977858100770777192674848194945690830871942044281451161295260098460654621600892997416482174062153969621933986475493443253759206929391237364026348610726002050759143254766414060865223911224722949584550490804013801595684487814591311127262343116372993327374943224421973540562091269808841898717295844724977378521474462879365576678325707184804946016990744854754520552822784853313128628521761162728661143856293945829005201436996291281783037266888408988922467890446066751346675588194597673305574867660271676841938198014134348630709349492622296742295996271507909409475851481800882930383195019026834155046518648940097298306024402387254349327315231416241014956048903616019212957919902623151901412300561514861970455120137670817479760739468313902901959017151508399618929651304462574568702620537567586082030911127710828955257510368034426378026011045202085010710341265282963470329341253004296520715580304031502540564916146775757887110449151262050766751994782701076594593673203609376639001331782087486687100078203171616846475567122569325374413982338161575266342526544434911208326457162196408498140627693717318922622635474592767707834587558826309899443889858316818362192897957091859950667815989078575205830633061697225069499290184218076284714266488992258654751176213230438473992716066936899192905793053128736125943945435916556016099605041732381626972807867692226718850217430067576152204519522823621264280662590107378022521838405201613158967551955715963814253798624313551503149322475508371173432229717565861755955090171825043593847209923949774276153303137243414647690603205617549754315101638207691992767208821850555972752593066364533705688930850334256131636423907560614003922671779495528956414846795536957765320637950455301628427849550543181232829211166600511854420186279109181308175581141797686430666766413071203837619395520752600271702006214682717660932490321027420849555233881137931152802666628196140900939008214239064894225148077202212114159897180242245045962559420247160707648296507466376701571958551840271499052455046627448623181759558975049234261421830515543353833238027083525)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [2456354751309061566943063714357,736385646435851453441022134830014390995975022058187324,425574947808184233476795006,114733454310287781233566183637665365503833002551936,270822702007711314342685313,1339477687708929922118978137682629318716036,3464772795389947734522299082195980771718445826491680139177099617282875,23319422840687685446461,31731822944967077964607,80426732188102588777034717509211433797,379619974628471217819822920,28383418739839072008769265066886208272268300514696370295817201771172768683,232516966707695718529838294363594683892896003103222698943940014926286749084639,388082455365773622042766304,960894954059975343436234405393783011177260901095779302,165507466282002041278224415580807244779,15603949473863637299037878619772234182981991435805957159155025106529204972136805870591]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 29685721765330793074016457953668672719965886740488556686547314346183373884540451496579725386603201503213961468162262127884996965472153897290173416091583173425440697908384680018219311820427437078554817268906668525802336836912699823155435192907293040515111418138344983236505325626806484090269765831932190972255308544742759471505519295994139747936076860722705121187778014126167130261608859254846504205710122707922658598866905758667745479791817095822659119999416587211973531004578617869380709272935457122164867403996480703035005670525964517553371369490453320589342255718473441816946334580039414401763050446125911960022510249975601207581071317927594303510171394004198156810557263248864641942661379388570163448333146429793438432946603009834769334530168526937508058214358358235958868001631257577245096323817480763485060698219039489284618887204673530595274981260835042651529024063059713659439410051675144280881591735291644152272724329788458116788855616123022072256143985895218692907207836205524166944622930669297001421172898882566529831135292939157080226479959097457749459038633977049886998244526649150243621982115932951572144319024858386866013149355170673220602713544207749777644200563429343761812240940464156693148480451649136168276838956664573293486063790813777300458481557225293462540959571025135912981172560872784630796663858923257535488339826011308132186713354853280543463172743036686953164610383457710674825547293831707315847522355344141196988561266692531068929921237502782048805583609803915513361011775603222107210804035233571485210250567235810633342946703151235473567886497908291640807837568218743099012865438398810648864654143089761061748657651166039655274269086124202773386859498213717484828289978330523826966054025543362262418436107004957045867203441372800148797739401767355652686443756081201095797177715244347772084447280883892396136067674782184324941878223849323388908064753717508556867607302139775754342466664146174068297274385403429938665044598500048829073174665128601712717105382770278052114984930815133882415529828322530959314104630112659409646329838046502528940379357241632376965828937199131059002806755714435039294733795014415997767497093385922255317677337643811182683030852828455779895367264213216618596259493537721200390844991489418166913398719604649578702433816975551096138561112048083464734163415640006208398027781306425872558392350998767696792232756671369950142114009569271595211890355881302204238534214637149118478015635247889520418388756850242847086165257762680741246276143461685500844306200777955271626027435209564750427921027020526161177393776850888736307877519534274066753349834267509711018965530428650130783150076449321773358033472315395927037469441956028815802240494162244066704041792044881144186861443191713003832201406703757026894375395982855846456957564873269537379876090475645381838306339159193718931330112626714236560)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [422945897874749479311804087182126558918859259569388903158055349317,213349856354515998466567698872810679372,5709649624617486269012535774159800679548333227,6179764406614455713856568972239547781895862930867789900976,20122368866503490612573702165146816,70273941133780538140400276002969623029098720690489619547123652723476229626061896673195746374617836852,3464772798805475743228705950632405894013886340969625906543940676267392,28383418739834451939292370257592656366110759957626267019078999752494198154,422945897874749479311804087182128749557802558748849001740918238622,159522045593019667945372442063025909153,1047163324318584099510851401232847665122313971558753950141637244338564867404853565674589433263,70273640715793296799510126116114394358836622170869025328385394066245995598219126823338836878164929971,1904769039061706615371253923928198973843029877326355026250311138031011344648416693,414716969213609941821953411460915545561025834400856835491499355576,742384378746468580863506318065575501284532746984926654,3464721765061938607483212123064461612768437373444790406735468121238975,9817686620994548962959421720014272,1372183346196477345108314239945488423235012,1372183346196477345108314239945487617928645,6179764406614456007869840534853740250893880598865168870860,422945897874749479311804087182126558918859259569388914153171627469,28383324386609563506438332860283053535213376811226012103395324357793197524,4716004356104033753455783501651858915049956007376691154694971898634857379563202763963543335922599960775667195,2592633573809646735439334492406865932595432175746739222031647024738515691207564319176575853382050870718231628509150916095]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 47940437923348916809492210076847556485268701068104448877950746023068445525768218143913836782809264208168160462439700391937365470167231365717325486611292984617045770256808206893530829251214704743474800574163681100635789843901917924663439541264598933215712666842550069014529501336856630545773827155783747228536655198683726388997201184593541524702558411453487262948917088192689659825615664426458076954362678625418955299182985344930482317455048070604687246673121763773284683295916934618588362041038677861156782397822186670097693743201821365002402960292580067075661991536678885525784318494979589876018225218392079587454988111507077786837608725269778080619519557404529443688629822854850609923791084822453385439112963645264271344065084863133156007035100989884833030499917263342379356802172684807466512494375870541073636013479432258281875142341391513875334977635484972001032409860690664607068411787222249358599739487092682372282737489110046655871721254537065950545449471318429566373587969389768230051872286028765726560552688982575580125330855440405371989515280634409896116790092160000068563831573228697606403816391866843808988533963096891021197687312850599110090195519215097632064592728612790800685950067386082004930256642969710399998295589004757638272515891726464007297718226432833349525018297435521246283111233044238340709608284995410417515141744407930504025588365301214398850597393692065217712775263318125940283165411367986916759341676489302435269738731242157609143920930911899797996957032095799888387406094957229194997508705339754784730111700411806279877136348894086089520277234054986450077369096189100793192026830143321825133431630165622094564612628367832752461231813654130482797989888952326738526622430222526694821449912400004844644163319287393068534915862545642852756696611169061490704283145247297101646744381983015949325444854692654745804709926207762133827626787722926903660666196224585619236803103088923608721173816371967957995963254424757991247591006277990329415030437820820565677869092529167663138844852913796747439098667204649342873121944157446776573317020517333533362598983788069179533058576022453622349192739915162535268077574753546057172573512989258310210661443644735290231162863350259851950327129685443939840611250218187882049757315009888826830941591891437490173330114245337749773906357554819829342184536207579109241181796612370468565870508996710743564868983558648501037425660152564201328006448681194083032944297510377264020861203047874567016380485039404312473456953629181659345673562828571933920571627458756644902361344856143996506171110194762939862381178562706839476991214829708476392709120940880489971147644168697571086783930813566242954217002486961071583431730202656740502674670980603249663400662237940643650744498671332303904844781302713572393437370526987897256331952728652711963943562279210860366611381721569846819616738422444)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [152214456206952561939174475619861999228,2047347418577496177410013833326671870897937,214866466393262415795725721125402154463000705144952757240048736100110319391652177940524862,186110094013833078342154258689424600899,28383418767814457288538539344658961208290074906989954794339387693876555743,518421277437269087087685592123018934880191402580223870978763188523927159438132051768494410375363241015023128388874233,3112723875665753588224902388272265973835841831246555116596177458636001578557812735]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 7411668034697397529363393645578939861791901947823647741714948856401397271899837105796782997769831890508263677630915831967693110792839635989112860923057770141043520995809993918815895242039631840156679564471089623678264003818451019868839270852451206477770765667878164820172670532933809169384589469705371001750153013547088682992292050829190751506672321722489185903911814715574814670981926235229468708864715325255149370211236888221612151578979887879273057533404189671473472637109952853027423725269101255558053273512772054407551085806189534150852661156664332177283565875422658866186422486922245066410039390203582043343523534463779914160937852843134891125433742435896107986987367353792472398816566631029532140614995447726754083144132947897021436795390017838782307053337249246867691673235314442265848830600912306345067926159228798440085100826287999274452222621644149163107935561769393710210459430348579446064441060822751253774103406385455687904636375611059650050216108186753775256896486538092779649288909740506851299865263697036526972356501991350137108456138373614600862116293910833947345145597501024665792702515983435894001400527044276948029720678389426917124968003807220344808088626557378697170136825837535443505178292217499962466156694812565589113799368972850749509726556660185349204597636603054948966856560985479211843743796635082416998553322564728362391534686293298175214233676150795677981114486989522684221090090936580429297581569979158671868556158321821721519771257302601928103600203650530740728525223494925527891958926584801127206687433980763723347715515953540493752458982029350084045588032647931485233998242472137416834375878256838028987117501528145702836765062264738528798758547061965464805216583807360422044302390360113108018168576726766196805708884006792540056020800727004230195628113374595314687412631145899043762592398680586214400035715631109254164130646154757974501191965608818412243467957301769200143713231911026358345752859135926990082025055171027457803116786706385360662365611077174823494069577898827557712272771985817335396451943949804695960547039732927324441473011766150981997500455800287754193173067733138231043343967697910228632957761074951148930061252872536479955891045915609018374901346892937662309738229311382686639067847837091535544926129686619383933617908845161316325745682844516607185500142821856730869470019553265542037871404809714860373398357190531883669987500711538854800838772509893569031406555401654052889125062866958060800432803102517537642496408814754057050691721562792873598030806631653946119954521532709716941310861503678222926744208741091184610186771864490018881394082339104725885469468483460983813904841682883500465680813805854008159892320616881850896710034995289716212882982605661309256072466571415145593192835427707463791058485953450238435393536536)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [26228816698396290990689174942065692683471542653851628441418903838831236836696483115014,276871612317917347922948106,15603949474768263077118808801626990525702081416965889669804004928035090246785995550750,3464772798805475743228705950632407223485271041129318855438367972045047,422939669224201529875477851682093169042829468294866670309140607242,383169562539947324062642541352459464357323171880022329,3723878398533656460770491019578,340167645135319003471582021928781073557856416112250866765662696871651828773185,10385831803403870842890248682516805,308310325320554328553402760,20122408600271945661452939466944905,3464772798805475743228705950632405891823376200254931217715438344385011,254546874990989035212790711546083462020101893421157250995996441237929039757793785616433333661387518861612358518744886064286216703]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 4633593339864419059380311850705429930068530681772693055865396095440298935997324283893094911590843396866121936547188735072896801956610505051907224797496574542812058689244192521030556930415739406299359164578434143069434177239593557218279439417837568636640940106431490583086504667685862832962023716012143794101339889672945799470113073327453532766946658627259983839159810996732355109396719235966494923353890985147361273448234703101792312145110511262617352329406225314100922293248221614119927563126469460405916130821758523642921109041407380878951801120421076984294825294409622043589911630261254664470200493592557902679696321828948076480846140266260244650366695350482185896869594770313270748674140271945232761626834604154100775036678811279548155893272104109593394225684711532443977404504924986246582515904484947709115317317255835341569723249912342070957461386615352166730174673669729705904328795394254432958594525821267321236075631755050038602528646183863710795435137081263619175909075671641902050345720332192978894199027294660805599296381906209837211504419113346933346750471398484182028734683069742752598318797522562129742133393220383059079046362804939628600051092872144375128761808015736903109944127508351678274528044312674686624204624584428612467547458290759750180660691264585464407223051429733038924240141542881676784501889341018380888627669159885344015707433159917527974552792795911831173257131164249524434482230179677705308007471971349917531412170920795397648213344748420665781857043285456125831042864935237979495347932451366892189353112850544349475873468331299454689900599643924324864812584139091491651158084082008114011824324273292672008282209595103055746938820214755359505450228351750458547309418816682746733069593219864485989395009944755457717902083554330780674658346636680143738682613592170806888572731134822983100561003609216831191145851999270529548876060982317792568151783842568098957546085961807887937637576348406717337183455394001925829112645421773296419921913074093581233977236336476287450106654567203442151077748721067623235598237741442867379568753635685582478652607252609839644814132923309880863334516240643451497440752111142244038369228920322957916912001854696923499132821019000680412810575688723899721656882930633478653487999542349656241378616265273690319159716489189463048307709734474347180268281675031769084565885518583022951412251341646179214457704759233710224973613240526106785383742684003254005347827839221031296500507608904129102801129289607974967115683974887830568250969820648608170046234031172042170712428452916148205039726154764256717849533175317664536311944055704741706640183141488101556332740318900292713562870347254298382757961009067668884558247282172843393970084844189341432197552265427005942070116343918379641761817502423899115898764029159846074737864740236)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [422945898291684050687097894364307359841705004598443169731293655651,232516304045699779346333531761190290153894406613253009787477303020203742769768,11374757677786755202008910901901701267931214509,3464772795389947734522299082212334263831836183954792847363399039759078,3464769507595739140365643395481597532997907634413238517478098882966295,1904778991269443337719387023927509416665761358836846083985104689831376353112273782,28383418739838670372364854063932023975599581935804787784876149466819638239,1904778991269443326200653936664462247691651797137668256516328162324357046378345453,70273874376046972062637855316085865554098537829671323744219560591123669954778486210789804437350036479]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 2466481746818142816066062648758437206346752645922345655383826825540221797406512311069571571062107461412442136047518332391368660714494489880229320905229616656305982799916022667461244958049570444496025322230560220603766654334037574864791181689673404728615621618674681157785822409291981281500298213715300845068902301551595894498206252866242703215351589292920017943910791042817533637328471330994200667988565507001778430524753152545578513976758019890453887718665820646249792917631512947072197723329608314852146424502888370757001190280485111307901400951438183270374034277772088377749201244507277815345651172968099248174191647140516676177879308596075332777257132446489242115722411683016940378717305332889991826257520793602195448571279789912121737736643390765309848594477534989080537761426846212127061779919527059126983336513103276047935190015794596907779279110022911117267080394106836957189201361147972774888834876615659662738050581873713360427719644006518504577009338423428437667711921339251649131298881320676315360469126291511334016671124058858545482011587669928921362511966526245894803823129759681230252375720015455157037364880933916232338514747779225955595331279062103971457953550313270387908687605146684432854907598452973341475532478339814820426415426438669427332463954377949610298058482878637878253637454756917140925876968492527909089812600428591917120579158015100623178760894186126778339337439168860752455062056567106715587015889111778581903067000789704075271893843809405393531805503356592256017088166334236213678913311747994635373739675862506639136574682898577788042408237649957390149141985585074392144492636948346565011726450280257869207156103850059474897745250994467719422221535440419863391840220820098983063142856102845117776998367856632525548284655950662116341522548738693913121103866606896907327906460030010447986158449872503244827296831920736807936984153606352804026361269174709639355894668318357380745609164499833768849673805240773533567682007128064508802960286387381317807388808483415858140700490887262409086479509895534797437951758455754106909306459229575351854504704423043569320766073360337430530526901935022763630026748506069250215756896982662835307422669687724189734953173983310123253196320831243102103565483960339629595016077780746777488546409635679058009797268662049107101853868487105882327961271418885915077755120697447284306480982957466265608257076768369918496818872225500784718496853594915071180821547352965520028664186734318191512426459725031181775340614763750926088623083846959816298737076591280824530464452828030576100312736999020500266042317255436537785309208140312493098475131474074417961306152593127144802970804901799363476385015188055454355144653298013892237087174577083626517915534956470212598344236096450693493432951522037733290517777311389438366383808021134435872292297051021424857785078779617)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [164843744096019576655936926515285472281,422945897874749479311804087182126559037758323739877131039393363029,19229834001948184766542715505783924,422945897874749479311804087184122834940395176378249799698354189498,1742394604990721202857968245374876093265085,51629137924163754798804209861099433461774811959153918036849891,1904773562742332152480945304800987784618796453491137738597730426100628651357680872,3464749760938326919651649848506197240722325284543667262912955193144557,232516966545944268058933082320516794062520837016571736721915786595827987690955,127827554252946083147371756339505628697374022046339286054377528529710860557887384932529622,127827554252941559797976109164850345847726658596589147805479246842707161221939747382801919]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 298646349200802330992791961085299373742763756112747132087872294882802486785971527311570318201222775813818732393221748055555436559176074117004764031759433942443442527923256799598877565509151444528862630000163748418753110832669521535660264772216594409271702501872350422880131742644624653584534348798183311130102022456430974150177088962030370653135311278771868972018204374835021579894315392345039225653146826013719555075212541377826468315316990117369396121247600231946651059503621211545997212551725391488912369780751886080532611363522358751020908415640766634895577235258055723171994250934938882856920416303527637233799791114918493903447694807218464263776317980902533617563461893720520664852636734775968699104448782121464532915424143128403335805313526526589822526472852523657633507325310923975862916652391876370759231889433971765699045300286372426600225140335828838963996294706463373619741655823981230657764189967553267042816605548790744713981943771019763309488369588387500739749926529346419316431856161171682316009147143104254362111523827476330372080964571405743500324071453879894516395078183476864342130827155884514239931096022621775581313773218161936842863680765954212182665707336467693493291200945091750411969815908512185594262362766294360102289907070350396048961897961799138354961330385655411488140975089057761406082300112874007396082566520946433428412787189991166193657053307293848311796146703562426256797646591896569473508089316355868628067127602755356002571636309525524190297614472738950693901569383889576619413024554164306481166443360518254618460242188081833007594609367615532623749997767721432109664256932727001362272490179435061123449313024855395548307718409730482737975362134575042600344931041309745649642931583824156387604024510369678045357307675583852806560448612875592974586399987792443278818801009420048630711830632442205922505449332493016039789047618668481526577745513384323582433739091335937608614245387633842275675470657395451305685501311693573072519428401573545830354684345893395698940453236110773307503432670286408066053751778451012907654872618733606569385773779680375240105250514137658940029027659126116470890725200417035352270566709243714740656255913809495435410638259011850253777142665775984320373040005789685058233309849448191161727915847588173171517063499936574435048545709883054837073397679519120388203551876531560967443009548393756387257046142683862572795204599084355178269571479075058385070608257177445245612066564847220090314190006975401224209975966652888545744696898061746386311358602737197179401350104737010718121589553578069588168962431126702929888252864573230949707185159190456589639600986048651923501523636291871555319156135585511653480347157780847728006657782789188175441684149024574939014099627926078364771336789103043477398970439277706052509423550671777294895161372280213155138652)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [3464772798805598438656235172195623260157446267841811640968698187920940,92085665541178270853145511465080985011710386812498,960894954059975403922031350756289174435326825639884512,212694653929521725426691159793784600295,33945342142024709748545,3464772798805598438664639029639521959462238351639243815375691389515649,20284846164659796975281009971017602,163512407106055497607063043837954635652,2525699947904613733223043643282,92085665541178271583391504706296851950059371411357,15603949493767832415449007943671901163319392449818574070410111079404933249805170161569,28383418767815462409471878530626627424284890849744306282553201151838173151,70273941125640849762435431446420735643038797247633688519170000123715637763266546410151308552422995939,1904778991159338956672576226187488129346061598791615219802587432642644824019613669,70273941088968233763165080522607490514169541887513735817512393846711899604528513602579814759378368511]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 536724227006409071204794436374205516462485450806222897835568619157375276733633350098337729775683622630839057840086740577683016416940955552205010687503285879897518471094789395472471952717120369517083501536232748549709554197504416710279964384829147136598125384198210207476186388968551116615419929817678477478411488889421810533619551311310990888310794617486069794955159142394657302131571686407166093120460104538347721674522516132273487009767952186490367479034706239802928747256462580212541759228449569252594782537906907242896799789515294939121292509152578241641205050034893044715299171085488989624333990073972122213767024908947531294712631277704757294199235394896026463269882477092116872703250477838844147688719429686138966657755001478242055670381880259126949638224837268112312606385291419540360075011951303509843372660188574570850198342399363802008126203051720924472452329083670095372408577181781955961011322308871993839994403041534062114947258074427771391296325195016942012454832605842604417765764461672953015537424206497714155948335688066059873329903400790224406322315349639472493823946422753375559786809764594108469182595701075118486534382562343077143369907994442309980747994809520507480750506380616819546317276308421435781267334203961407078593195598796920572102811390714611108153780131683020296769867306934934739172621900674743402606532326582155657187899986004219458741546478191245048858662940795019523078477957149248854064336033776652820385305128797526136856888885570813747292241281140142841830505145215897376196216864796821401734898020298966118322038629759958215968877753653249331200791327327689667331748096842403851913102790787584244462422173128285873559482141446251918363200752056737001273189281294683753466984411599355400744158977084400320172095278298035753300313011055474103454065590410665298901602441779121363295607660582030110584067865638791848081648234998484400120268295918873035749716504116796960523773534170834515515298268319480930245875712910443691104511307970827587873717478165229635207654490102734677956259478213887299949780428700515350830313558162325277641099362548497775689890778495760101602720039723048261908036370784232937607389904891056302205182615206246482543505565000298392729450936774058585276202442546990559034958733914197610656466339170012001251656359640592460555935686092424158213057560942575961361883960752658999265004662264018022821648470314456174513519170273104870411072272872308118600145625249381146003260642359439952713510680952051811352936608091984288546896454787572252140106159402175773744076810776991473036449197888579797259659394694459571963343780875596652507678908716332435518012315551480067044617574186835388552944713327193181882602619245240780882281038859263946081878612640641741747656109279184248219946971940030665885554253220756907259858502100907467369512384275311611071500974750975358254728072)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [34535710009978527070254,25385314061759374735481,299844891680778949317245050,422945898291699028156278707543410798813650479971313815925971400844,28383418739838670274270173670901336829407282828639937907803648858149271695,422945898291684050687276311214931346296868121172611794439924267442,232516966694215747004607739628600817801478729016997747827312307528738160949686,1372183346196110948713546457787500084902331,414716969115530214782478924390464872485593344092826189872445176269,20447125229186972518007435821365711,6081463161960941366180433133740949212326535707958424025554,50624630018985622590793364826525847776850296992127339136465370,1904778989944496763694362786015420368326204107638546856183080941657011044425316858,50624630018985623973586584406165927421184752633038744824232447]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 7594913403364907205934097602145295294795034948926295957706583761037922407553394555516408821159791620312055114476283273545816187727891199139581529055506000124183568893818133240402723677004650014963979925333526580684194032700884915012075915222804718804181890407607260541586018431530409336322644213642926148401459751027874002544407362513730051302401091339947839774095039264269171503962289498426360981928028715566819264958266085907481107275028555318911931192465027392195492231793048561606956317986570992031198374012042926461578356626276283402759559314171708393835126567950355759624371054125179002875537631857673190543045049896169721680109946244321089082886948482559298099711559838007706424796827037974363620198968337568634118038675749090690709163782081986259413663910461581150161301453368818002837092344900618558400265193221229164021393566749069009444417685440810743197351208323394737562118814934854126765047757136998994159948191842165090651099055294068521623678483258157426530462425876207826979067819875267614683027547494661860792662504957665683318862789630775303236086781615067970017785789181961002980600603205322091591769828883450266908479356749135423934391916726784192164495126561667557424543705043622511983992950996303042195215067639729316627594855931577937261596610798942834711157890003630563880026117547368940203613711220727576177446477234741716311706521931961841979394354956330236111854880741574639479372629666164010676704433562866722098868362383715297207205499143919267450240997152709523663410584664920895971855421245168803342624552773919150618224286885978792408210301285606663165210118418206526625061490435088572514052078373599968628216870329376423722509643697240623135103528282715475624614227554176945275860579686928384853099192374552074431773055883822473854272322503039954410802666515745186329438698836857404853637857846436477365694497903559499180187940842088456062583626615576954926003163072519597082307052031946937577662449177566220922675273089004116199613047270231763631788109943539309193230134830168075193412899236109820436301867292335253513679092737771888514442398556345814573464384469096984345523315217968591516753634699556497178023141869535314781528262873356564280182335737888159310866941772298582966592391009010938986338990342493423337277939161996386536141750265926131147296437289437605389533878838205413343213778174891799845089225435772076007114013940158072844483550288434579223731282251267488631396169808717311883797836126778492026507255191555854887525409078132443575097420626589506310309897583707604882323352357057827318724008260127269343554365949314342715500292867045553556122838217917743956602477523510430136298042327330662574614274389641524436310964174315273838552606403413116724881413857932158202290421268782915228229496890531299495450207571750279938413800644766864801513135997)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [252571494337839955330280902384207968868,28383418767817270214771669894686650233956839804427097549117478966200810104,422945898291725966554457990745999129132487106499932114074603535139,19797890041791246993900453969017636,279289906697023172663294758,15603808677016167372614820283725537367931874075846938547979795672181943240427574311729,301050276248127125394176818,3109856503562993133414639057716,213351479115628419907358341865291987768,4103816290599479792122311665905450514641468220,15603927260780637428551741404326552508326331345293709650980817515771867300351706053448,2466271567593102496904482962249,27585225986601521151314490605484889,232515751609401351747496588498815881297844380750281829179324787387264188463962,226096285172231957805480798,305892915628477941418539871,3464772801015604143134239033675101187899281601987442786591150441413474,28383405301008374832532486742292390540542351399464136276759911487132056420,2525623776427347999349089090406,51629088899283916271152125478938625580787369348691306010819432,85080734083956028926662957472991427502,46773449806549502104435078530350984275945426697135,257528208872237526721674160,6302292200999905342353088488295511260016630364603126037426,422945496140238414564235098243770087669238362343404087611889728435,277154422952923298767151708064971570102,769322778442371255615184975570468842996595682407857082,6302292200999905325999596050505516128494728061757277780954,33832327020621848575053327468772315,422940675326105637593408521360147742790246908269721919998426790876,422939670205181280796682378510819880679547443250456724779974966237,422939670205163319671507437424026623734788572744234568282264222686,304677644146914148392287199,290170534095339431124188128,275659882268902548737276897,34535439787401395223522,422939670205163319671507475550937840831423013180584381833527868387,422943086052041860307879600378796497130459709424793935321930578916,422945496140238416756576893335859197836394513450117893839517563877,51629088935201780510196395596712384029622740839755504186997734,422940675326105637592694886624759021379686934457009734613652650983,232513542619161859723335694827882095884889182900998004775155643547290460896232,3464762922362603819259398583894048638187203233086336405156985954024425,166172485690399667443894345171471875050,166172891338591740477356867312026041323,5284572486431730563065270339562248617437439433114362088648134928284652,5351972353099607162551937877279797694121532294170713519850893953907693,5244132566431004603373269816931719171426983716480551229926479512910830,646734919404944565791333477429899150374216091086200701719247207407,659898955863514214128573230890357954414077978011269340626036079600,209388686248229963884454090176403845701615555870183115948572592495922290387291325441063921,232513542619161859723335694829343775928184332520178391725363915367959001971698,232513542619161859723335694829344311211409958898786581564223193918761566387187,28383000808003156704508756560772092362919458299430668396825078914893134836,671993695559611855983024589533575388228435957975562081447525812674240821779746390239538356053020942416885,1904750941136173954853566330819022587831380054127327196986313136018113590633348086,307085753671212168977497079,5284572486431730563065270339611255925955575861726048685398970642381816,3464769504380833095104101143977044230921373459328472104396940056116217,3464771149885390413316256481211907536116565500614784772396397957659642,3464748112821587916431666311643351733209495742312665902278311077133307,422945496728812486516508424864402717011504122262589756721073142780,79750602738553392329095868427750067430926151858471758771403773,34978161645170424462334,28383000808003156704508751810222563554627628902939411707680642451169000447]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 7843181708246770013906411014886578550898701593454904323906224908295159460222936602240027307332140251676946006746519579869298160372563565864235359186896404647471725493622623009004374302180833222666591219457537531269274544985749049263207421861277709956431658028849577858828652363511964631602214120529900048122181972276282868069417848201795503405454765563785334544140524446352602545140860999834651245674312760835403773019145654095473262621123675027492670101433095324588695641451088233078795982361530332358014081865290567243824859813765360253783452050438942831610169772729095535804913413627504891142771544451467219012778358752710463344422720078190471431572601575718000510356946262596665100962092167128115393724549839782260536536223057066723682830594963123920042642658398168371775223091005941731002742737003472388543695380100452970044481837708440922360523226730357755678882981216982887416094766475259028118556889264815834036564270144474563849934132733895810627307902525610346774203321314822948238060165573531312386909799090889128862528541098166309249395185838188759369014971331203043246753395954326990886840762582395544116907670224658121489574975683774612176946344698095179455344615100952978024617819116809374208917526002448815828587289065854343848754849673660130316556817795739702929432205907545647677647675110701098526337884359036783500181193906309555935544754571557055047535522414306520984274301837407766109871162861295684534330761578337120534069532392327918620903523901048171229477232196577015346393316321356741414584892093807416417597705449942742135046908069586257866844499447149537282038699369831989547145256620167986980460369641894987229881930244125401804228318192928653410763227226385467847048697372202309542656568563927489154079487048419784792947525216070233168016326281639789747798174327090971355234344152437561233712764272540259498995887721284082608037876421825166260112371214302705777096559760990417890670563719265926310055731438626669945028129669119675761588962044385816768859993182223372484520259357494187771754286712714122904040121059746630217640578273011469606518088407859455192776489452498833881557984432939063625065026740915922563497163301168613681099325234874289275394551105403435637325130474688205561352380304421767316563791336460532051863857174506228729572961788246455717362900466998985459847047606186833722305166195543987518976566708376901796795578453269245137150927232917080951413178159209323703018498486130901394430875700694133522172519621079101387656839711994698470451691624903871372504760982922361089611553457371596083939692097953576853058768467964365448127512687844779732162217820954937574867611495313716244457523038705841769892280693350771135050901089207873106555668591535626313521968049117945787669943852565239231622701382169224251737973672985028613030560500229889897179185406440673638044026072019384181315961107539851091758752674228612761634509936519719442624797226752603542114025584327149289243388284112854834952110153059093025693126493175324753879662268809176734015038071933228995133870805301756558432252116601595105920525753334689313835976290877728)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [290158726161244713024535553,15603927260780637428551741404326552506864428278201057412226091297630245699407966026755,20447125229186971148844974011104260,2069076316737625408024875118060076304088069,21251820216580740267014,3169277630613869799247730162697,769322778442371255615184975587394690041041010956352524,36602159508052907965454,3464771149885390425289609358669180698778179268991473299002103511825750,24339485793635942417332294083853658,232516856279754165461664513909315353338486656556039998977478447865159658421738,28383405307587178327504348357388694411908376057822792960783378244631870975]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 1110288786893263070147018546782996223304176304229250353110996691198761854721862537082553032379251135172660627944168294269027024994921452924971869654503225758858529323655085768106352396889503411352618304968981111724172482074563867498546885637192640945580322484161614437966744340987389122445634004376413820109929468401171926017632014640024321800637422210823422278208933442916216676238313516766890702814167456679368343662143214006423817539174812625807353887550558186089442644720754477524654442291380211758309436891056350765669793414594569441632928934561848028784277370809467748016722079262193831880579972790391424886109962970096934873378405232251922114568184072297033775403812995751869405797998006200328740537068643957429082969745260133093119399902428075038203846160703462958764250637525260372974651431268439961504708319153299056799506739845380011494921258373351106622388022185652851984543020102128471207140057693727832701880859304574446154640825329444821900282123653890413656980407086741344084649693372350892669806022302523684993448304687002252416688744772867207900735302733958279165863503011721934726894532991698362969577259624782013336697366997656949065099074079002166206770404767094300409371348296374774251636507006742985537897506190297054909455169055715000789820953704351642426946327903461977114127986986599167972369502023353733681352394588586124140999507075913091033465009431360185435444615540935540901993125851364973762357536449379481837226190193348026554865479466130325768571752110149511344059226676008512674439180433724397084827962364155470765019884118270618467368797388824148795852559432287645053508959567388525094377713492355275232206157261660544407001986118814798056028701540790791183680222718594215316471254267499970023555593474511538376554331011708980243383584618156283803897687016780349951080176084990495171326081521962683152777794970871588839480362228306603104941715328529427090187238356955112055844941925648631966568100106872347927511677491377996057443923527309834879023735472355978827781038682959229186728837822000400157015910070505768472737236555897965200015954357030951096946869288279543564647617849098515207608866512736467880260094842592711349687710645131874534695427978343882221347155210228565615416420474749028695174982997866581581770765244048579202128778053528439870536235136156180298750800224229039210315213884646544788323882219957794146379499930171668377458970999809256877182861414304879888443923862417992281482119585161473351750987493590638670863309175327426970986714158516982585695584993119738185491182449809366755012283647444437847250444751260337251894110750874127986101287425257180511202354898121171742802347497575177640429657413747374368997162183440172190174355928361200741520280699566889056453707878492738041106255280285548175551251944012156824754175013226422310576459830357497785854661549663234)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [3109777922941762106782305304071,295009336624980509334486549,15603942085786120814518248669495275276836357227863981401146855945541715895172245405317,25962752094399687247816815367077526,51629113404235100944582463499637650184883261428073523420512016,28383000808003156704508751810044201153835134630341247149421304066621980433,645089414847623359749178508247344801933273926212049570709474557714,653316937634229389959953354160131554458187605540217470026217602835,651671433076908183917798384977574528511377445061721300632360369940,666480974092799038297193107620590683056222067852423519402497851157,640152901175659741622713600699673074976498294002286241588920106774,646734919404944565791333477429902476996429237464820561042314542871,646734919404944565791333477438542945905338555046247605551225552664,28383000808003156704508751810222628896153318547105026297384980712396046105,28383000808003156704508751810222694239674067228575156517381151271418773274,1531978879875396116377287794768257073182733900115190496003921137505544334144916785069904805660,232513542619161859723335733742556468241135260513530316140616297349264889003805,645089414847623359749178508253327139398874004639786066963900317470,28383000808003156704508751810044201149182349797925612537062999389962026783,28383000808003156704514743237032464054193675668473979370582807249024761633,12549970983939244985362741614741561943512907069887429005688259342659061223572282653784927437242147,22828264234593452757258531373266236084442078158113935029026594282658287668078811332389,156175099952382793173828186333483813224578360886323390563008324910552872789068297842540326,2416734624242149630103517413160,3464772795389947746496016978386793712867118337754359153507965848174566,15603927259875459524224940760372178412210793097247825212313268181543199139873420132338,21238995468216089307080952760338113915050470494724586520406954277720237350745313200254396544101192506009188022478778995130367]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 6767106237218973984638293941241566054896915384844128440589886452112742490289910485842680090072510901802710097743289333361182087901139991755359156501580572895601601964611117084819461519871738164112265171453526568922450110877966624154786208246294893524335945451356318634490382989725040687781753977235271844514962392443167398399836471872967537638811407791236481547524646733313722066693486518767131636507575682942617236378429673013460125550383364496800191677529577154087162712442624716891778506960638853104429472951830509411045276695631275308832010036073049289607277387757039921326338778048862417626511863604779581971440398771089820196379827314841389138179267946158170660716179381714023708158975531729152587780852617630426654658266053047366973403527350581375352386064299614872512275514629146150588192411296863788193821055327438000739171249505058896621220458720871977212452950425564235914211910224422074814399274678289863851930350367966545080390692043835955634416046900099332269199825300930112009767674248283964418276158539733699902848242257375739240102004971151162326136726608291985311542998474500989781262845360617267382369604735581770408203400884753461701218502146415194869130426060122152595268720517014572194835278030852344251590811350069127760711251995838875701789164717686855905023963930506340873156064705246943209179571010333846636574957687364139099867918252780216123000195526588048472013927718267610885291530578985745498970409249217817989213613519614234794276079975385144913760671839434926722980748040928688945530612101924860934494448728201868815593136458756257535762076122723912479009547840205519956652553989905646936640111589731937949876431328180952984607836102069998866434885789376126383130359364150817960219679414695616292575430255431724607221552321019918770057700379251949494682297425945969463231097372035929490000938960182306782372045660263821450278411618751669785269225957230699054518994854330293423831063720076681020550155263523826160603710641655581405531866089329367692904169925502820632958654557527369622112017657279678306076766121640348458885513027977082949561146531520469994633200872227096175603818600786539580450679947908328556866207130653700592201799399419301995426777589346987534238518727075846635082910986937890892280459175560342215480155393109410332976572978157234341352887806037319186409386712528206873812607487293609994380933208009356877495312473639149059473251474536405752058729212020085157234184847374747501485652450023585751479524594954378240589824506035853896292995259995168885190754118115028898054902958461135295921106778967574985365175465191257922722166288159259159915486878361457083925307200231557939516963627711565749363966493558491806250811735560852754712293917527760961489958491565210884649507520917781830786429121445597373490119842016884955328038691271284738572409440678870675003669239510146134587071599743035368197476568086351122964184416321019720)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [30830530399284500837718460707815639,51628377710592687136765736211105556826157534504147067675263377,51629113404235100944582463497447011241584081967968340266467730,3109777922941762106782305403283,24339961217017412576773608484192660,10385792149422749001145461331378585,28383000808003156704508751810356520495583198404955806907930599207008649659,3464721782338263710746506106613041604244898047723433022331207107396046,1531978879875396116377287794768257073182727913804617798545930095470104288320407995959152132559,310731423983107889224499703,422945697718682639628744903812917350479058623438628365360429974011,422945697007586747177225086065853038160395081745129271459287319036,15603942077645262670424838705896510340882593904023499044967534405257719092351897354749,15603942085788550498846596767678528539047984346163286476109429569758181879240052359679]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 401477465481276756191569208905167678816901376605707700461603024230583592780129456584041811123984111080246549589962597427556338493931862657480092720073512589979979742010403779152832893996571739296343840602705171901500874880565734599932387705561939758899083073385653919502390559895515589910763696846119182444422555745595540929860508929652690369766440310613069494687905870390880252202617632390175257605445802211197257901545565914595123733616150547937028202270020414275408421140517579245991389582214904265745555496188548854629217798156931607839073842123914833348059231240878372758083153255887791422914668666955932193132155975441337627539236272505430964473494047188136198337059316684114644006056823965841714839537904288743912217477279288872415129074922963836269082206262800284249978094509010578660563653290402137179930722188277176907799808421318358218136499667855988735783066279406883445282278742405180139610265116540801235173271905856565406281004622097630674705921511242953122435758874622048736243765849662749296519677303549104500742751120296959344658382925494479167777162781133609856260302056110161592763681541013400706279912561011727440016393683735258517578263169115212420168001217873741378175032440587744965032286355667551581914892746081271353194412289299545966535752997551910360235940185931586333338099442542531824733896057178971377250031690159265659556251676025882103036961716196315575261236722818735326141376406954144082505579601883754732727495210548306793159984559901449011505637533843773554389877058210405605242020414316231481639102946083278807877286603096087483060819162188839609123779993152238294364958862769666938252657159382415228704190330189597666636334549784961399835949714453884967559387678504827935454342677734888977252192152914836494886922885709096576134737551323475621529682293367872589557062673233844545993003687533910031005206718182089495980477464920957952695883709862548844674371550412265999483844512429785861610611886196717299888863315414746239574758401302644832861321712326908577472311122777065415045299425040783591955573484704947274627997763491440491667358443421932176794536629003149106560444774831448234209050460823491592779974776326252173605723715027980235201235745359903938826409236188307178302360743851627002885930335490298999644249872956500809303871784576149789265936981106394472452141183458913968908251199478274646868504267132201982108558245240661972415868318262162296275661439378626215268843016357039611471953277676228632950907539574060055200788696332061915767431504931727044692232190466487240209900259015175343092877709685651952557159783874699052388095182558853891420698858235147977990288756177740391696171271169018696918245599226548558960575502849782480446153159878436254652898167148115689682094113672944886093587492687561660143640826748748747736191931432640189871545390452688567755699547282988930174601847382013308443317349925768)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [37488323863312148054651,33059411797997385597564,36749175161640532427391,51628990855487165093309460664693285353134168700550267299349122,85080734083975371739830841334800859779,307100217071630416101819015,304675871025422751275336328,6302292200999905342353088488295511260311904388164231283337,379611415068972046080721546,252573928345834637449756245240507712140,214866466393262422863882389730799869159481864999467743933378158203140063409659665147806351,301058836456188620181389968,85080409377202842645930999019253580449,13381971624003563297959823989270695592199373479,2990994923619346664105025159855,680645160330626596670577655255639759176429,51628377710591224698360985381203721887535566691478693261263683,64474454428924465145944010310200116037,4314014406414307530458355260789380240989494993815326435007948525585227,51629113491048298603462399448038576925718339486991598226424658,6302382007352917595757608717178029623040379100051836519253,422939670205163319671507437432666605707390525918109314174086464349,43204940484966876809023267388385051507,422945496238413913439424126322617992916017133352161979537279599488,12683955004660279010336818668176483937526765364302322695263861936518663312000201334868075562845061,2379065194834043080642168989125668254415024431027829592266669608245048075690623883,422944693088177806535966325839872168621152848783530622678457041841,51628377710591224564556518177217053856476436622516091020395442,25962128094038380723412692691305395,310731274589430566468993973,156175099952382793173828186333483813224579457012551388740196977674177410001333039791948726,28383000854083914326768596793453341705171050391942120403462665724467528631,28383000808003759968469089319960963220105642553963576996380343689815180220,28383068260527779005497969069602688238796559366438770190709586758950896581,36749301304219056882630,299840168900026480161604551,304685909206868138118923209,422943086052041860309039288147727938119913212784621701558526985163,28383337868228401663701145327823143208422255262597271221994060374147515343,297423793991242603572085712,28383000844207672591828354883791961995791605233055469201276970033973478353,6302292200999905451243446389912356160735649229782708569043,51628770125233946985342058342443487774788901378726755669296125,51628770125233946985478203857812917387570743461764593972331518,51628770125233946985478191227712929572326951370415969477247999]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 690636417903463952271611675117623522522277354197428041345956489462215797015364017195712144080744846851524982193329770684156730647100544189843605328492502269149525486957663925661548964347832935787023152582906556441146945011869060398153016031766383115403515979923882868892071912839794454635063236389659569952109089972808679210410738905414636083451442177552996779758967249431204174307011019125859858202834347573907140324492766546794213460225189782414277846284929079007341258421631053795300630127961862665718048032308406568701121076236232887294325144788342268541712296428584388586041649622367425520773967825105998052172735784748134299428544347672778296015576804434949882562999342119042835970417102173622122180097240273585096604191158545897746639905853260634267356686435864852266391827095641695314179629676043601536435033049139074983383963286836949068893140158040160704771644769930339084063611800461840159175033980420775246226087550137049140483372237713793312232864061379893427550623429257588360816603622964859112822955407883729495897259915975418448141818884965364280947608597014352310511548770164457183952355343450144033982238537889515662157749536282086234515661899494879127983826287639431397500325596382235422952532664763314800041946784321937721044952772286587334777816194674334392375050610017306885492840829513678127538384029379185347558312050956735386484414375019635267466935323733965350814232100139732427936170308765519075206139813167892694752605821001280556536388936300651425808442671984879919605042248796473207417285544961204468720690239094695045350870534921691195684639867974440062942424742207697878092958854077521206382666032247581092781538031093244301353641915058712536432047933460189176509356757450344973184652257976015348395658528986182599721692429822066012826924927570971078821094889700003892122045490387361646874173975955750963232850463722037162660379681459126686706761766437024310940392699566537104308436409430475463118145614355884863344983296424873039592356881499808219275311455486412836667836882482284885461375966950435191969921222664840553704707406122115919812190646811548789752164303897760848657226043132690962098628322037769913750039510295237528300590685675955224815708796925661870425979328113648165212109123188548434015088625497775728069173112944731625778661672199585603281839859979681320671253464282988563087968220907774416265303118871923172523266585409216210546822512942342325844971664523790830021389859270087814882171009974494913369815105926887421819194081702767422330189881749439355193799170004693971686092419004359374333704665783448474181432236534203792457474979860108112183241873604837041949552628054541096830309655579596296155131595878852629755974030048857209375208245597018280410257550077045754758537794415752293656325171044736499493332449514534810450211047442569615098049292207667280415626203550126176441564858244923269306623546473969716021845700777454678483576961919283456514048805112490571584340038886748243478439948360680106146363807242325571297598029011890799289992899892689812238612011812260505528028602762617031544684354509092954015682705746348900137590576162079824868711720829779262849912)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [5274040586543808204226472801387560,18214425615557346213824808942482531733984878539291999542553569611712160740564785874112,769328625876217290540666257461731687228227481097913588,28383337868228401148755702640185161435826172366331128481149151895723361601,2416734624242149627904492619078,6302382007352917595757608717178029623335653130213232919902,2379065194834043080641565651752230224096768556103675863702411393325440233722660233,232513542619161859723335694830440348236420694770114171050120129117146221299082,6302367041576151327311728502084285907481717928485750490508,51629113488055143250208726889341405515993513409164510835426722,3464730012271457398132076302441734404149752731407170903888911196407206,25962128094038380723412692422673831,11240523031188014341991831769338857868953044393,25680714168521618998699,1372134159080845526877290780833090039104944,3763492480381408793662777607602,310716369151840249858246067,6302385009644083379476242245564749162443871781426222253493,3464772801015015554084817534814001085799339446420415118090841996707271,289508606094098491715681100940114296118338210501763118431047327496210150770121,422939670205163311267471446016907122889574487834615527426464073178,422939670205163319671195226986593760745149353280363993208193992156,575675648168696359402676904535870047093303930601313041093088203964939466339498655542405508019777237337599]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 2176498114117434457669516334458761787146400281870304693382598413570425400491949284187888481777499080622614011074757022978965489654499603625116982302751802094636029522987863188367944108436413620352358615262660045706207340211712476416033890615620879619770987781145263524591278533692538845635981457913155828048025878333355640384205001141406867305377024304425535915831864168816487315228293658934078964141478515300549000794520055980487921278788803888831296271687624197964787543555440426710006812797731338021463249468395896889721740613331111214600429648529141757261163140534948674926544304209899279788700960693370825198984197818948550957112899991701516733910322400464876854878357854866544199209254515566671669158828793196842547608914853574549173928025876264852735707942080168405216521362476374343651212973593889181313705738672552154403836148492684372527921105712763073719058337171207677430743454904321283191781671530444877016293815743011373061938833060153190679262106208825132292552826189313519005076612896061798927711347955498280400290986013795106882738614642526305617860166890875016267849730350815927664107289289832202638709461239414061448061123219994928967789567402605675248121112121664929362834659804452109493632624899805058859951236445457554916681284836314934326409283106778476230726630650257471780019400832684054536589571838196469191757483674627599931136915664566140499874596565997571512557466194417503556159121038439723432628883549285093756232832008430839098279637669332835721104731166945946607163252082260499621608771184434079020301221565793963241036910717149357429328622296458565512102411849863412189532704426256069709294238841311222194097184815520044919055418668160564364016387947451109953916892588655874748605477306681705637784306067526363843300701699069137727072801037528811775700516799560683580458122274906687151109633972567233309361277934990743903787820395704914618629618895919683598995921345249868358275584459836801842827827722914694242802889731583696257539817213686116379243361350953740041713585546063236996870222870966245471450536546015524244523040557005805431333018632075861744435648102629594215802152152287171022249195407096912315256670146646600471988208263098290920245142685923515160645912192821859073890279924504551482454102402112393984899170320488423879916857212972736965444781691975035701792252265622574523510296194655188155795653494287647112812272901737855579653308185489729336925654932585702686123144139213048408736046497951419763040334883001071392895890268377274471566250800375081743691854907411452249144704074184786525581080985093918694551687854326348426524733838792624820346234241009634636410867103082097257462615620233648448359294540256234268151161192316354511347509696535106663838637822877142483934944231936446668989377027046536653153092581543218367873604172137977722496299964492752274710956376907261781138605844124838342540325511485672694862858670297366128416630063630742564870120670155573800)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [6302379014197564342068432236031492220092754851302279661141,10385831787682522525606837301986984,78203559401422734176178724828289406411153236325598700295672941327568420194075650866735047330482439857,422940474458850105219624029594286781333774600250740075433410086581,33832327020620519869034866662000310,28383391779887784715092796572128968713609524296571793164526781197836011228,51629064364377793236002863144991650280720462760911925748352736,769322778442371255615184975570468842996595683482322662,28383378299914451115226023051042884844194409278613690761372791518568302311,51628377770457621078750048486775816248843836685206045510780649,769322778442371255615184975570468842996595682677016301,769322778442371268245284963385712635087955305241167637,3464721778320697839906584867801808476591508591184760071247927425550137,769322778442371255615184975570469433418531023157643165,31436639010990706182046,516740059376569288461090912016512255605616983378955516154900989855,46051916347564962287604597697980115627228200011248850853607348218733971361,769331914254901285072232215752605298865021706946135971,769333375756538615975150419437438015148041362878678948,51628377710591224430599583204552508961210334540861202022451110,3464721778320697839906584867801808476023601121072554372007258548357033,769322778442371255615184975570468843086691867433027498,6302364048420798073638503000276082738828984445226282043337,422944491803960752694197830906037490957400543226710670758965594070,51628377710591224430588684862916994221335279705523690648029147,575681117530542864496093358890391866130211758558751014207835245686218384565334082586518783327655074646014,51628377710591224430588692839583043145464224035498676412401663]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 9407806382234549920075759345194017684262167248978523246876785621229642570557805669772865690844176392961657009660470273033935595412987555183483409795334265756067176041755167233022802048170193388088027771010252482258471669507496084018085226719934150360904996373250847598395613313735271399427191415593345740063356581911308454024553257275326337008609930988578561307633235424338238062689525738066309947604138066490957826210496718408766937453844055431069960378443279702307267538136233800603487290043873601952283444279256080610934249717438314901770538295832721361445386503069803922363499014055124907695692889139676469575238795328315207372111855327775867192166664119891257605057657382116812803974008293162238577751206314748992666001496194058204678449106329303054809303057233748113224719243688279244208086374337368673424448807769257507758132200948435344576782978480173252829916530483368583620582976495268581356378347671503239554777617138947828556788096934499868213986223837571802551580629424487320531489918521974496183052629905348637880759739579924070743091154806697758817777621592702497692542588740655740741545522595811228095025363628602416442503572523894867646902648951478698017012686238947621842640942363606381205106774355754929324909208386643319601358159906649020429734620571020035013050436072053694637946248897724717073307721030115062347245550479591959066142105892603215725147658698834531542419104150535463503144450360477548592416511749463236896968016815215671409357005085208296745609086256623472339192802076402706860829419122988805386290190564977226720819713139244710762275149824750774662782106159334671592913899737467490727574976533650702946842840109395569989178260931827089489576885980640987743243000214698460020588616701710896723869855001703652897673090613502393450107073571223862036609492190797619972368293973025103082282076804710593494239073132192371564851611526749659347736227589280282182048595165646873340594665636234415992700806207613120936991201135318515140774579441872183953710232930466715996828345339104658102046501104374558387114697974170666144645114007261893080811082137152867797077699929902722074364053305791616091657411970817598728031199814440589213521192523598074122027473825442928716655279169467032747383764743005539895164481085398378632969807888335573462992158656299315495892070947824249855161040566488486822953229730349276339484259107874535095570746939376600444960783561706750514261119249166554655066681552987916005079029308450913469252892404977593297745241444545871149406859483492287657200604578671568813278683808196677304527229259469332906664578442559097594971376974477518759782373912951387362882915136185021640203143292766809819235807510935209221358095922841950831791006094728997275479433576795581390680415432788936880438853326411438663823704635804287414757890787646357852761528396005473602454897589326723096875114004388907554917344721482958942886722044193025529352368923612001576148868948750511686519578525013508339574846848841492363115932315977057671433861789759863711232248316047765012991449157707994089431127276217957733017644040173049681410498707396456)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [93911471977828522413963009713191997436107871406314]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 235 s28 18432 (Replay.Compact.unpack 235 18432 15388999602164848612720127732164979950098048630445546684457132032575447743341854812844030159339543704543146556896978530086732843281488494157012373513288204000043864826307005302756140624360187983157529464118878518652592436758723160330581501891525730164815913425494166023632675389237064575458088255702204105603153574857567876368931421609985990760545181144668306724506420726364041630305373370476781069806883363693885951769174688358365775483264529161333101782773195791582473778995683337200692040308258883346636710712382847443597024635985764881260424110270091788396122320212983500376353049149025407277298424589380652039308903246971982413511491909789971863015478428295509591675010213048731562087714524607332399957391120247644862893243595875356838981852800206146101867519999161275732449383833053098195253277085103038704355567686704498222342513187730228024288270724061668837511810856849746027266326816668840654313913394593458086501233250124770870334365900080995687272760027294785005279799456327657096743213820789602542861431532934091580155108539128931835085303267096666452530786616142119253224023417107395035274135154270687644083889867971631625677987100338841183041580705117507398416825211811569009371981899390382080375254886599169847203434734804001305410302077370657098225993099988346986672699146073350137)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337520581971511847782520680513420757964843802760180153049939968 := by
  have h := step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))) 18666
  rw [show get s29 18666 = 231584178501592337520581971511847782520680513420757964843802760180153049939968 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have bit11 : assign z 29 = true := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (231584178501592337520581971511847782520680513420757964843802760180153049939968 : Nat).testBit i → i=29 ∨ i=41 ∨ i=52 ∨ i=59 ∨ i=65 ∨ i=112 ∨ i=126 ∨ i=156 ∨ i=183 ∨ i=192 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337520581971511847782520680513420757964843802760180153049939968 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337520581971511847782520680513420757964843802760180153049939968 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337520581971511847782520680513420757964843802760180153049939968 : Nat).testBit i.val → i.val=29 ∨ i.val=41 ∨ i.val=52 ∨ i.val=59 ∨ i.val=65 ∨ i.val=112 ∨ i.val=126 ∨ i.val=156 ∨ i.val=183 ∨ i.val=192 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
