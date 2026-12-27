import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 2348965891)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 10939949187))))) (.fork (.fork (.fork (.fork (leaf 58638879653990817760051331) (leaf 1089541)) (.fork (leaf 11545744547843) (leaf 20342374440963))) (.fork (.fork (leaf 37934560485379) (leaf 77524764762243)) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (leaf 7231862348606289805445))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 39033266823171)) (.fork (leaf 39033669476355) (leaf 39034206347267))) (.fork (.fork (leaf 39035280089091) (leaf 109410601984131)) (.fork (leaf 109411004637315) (leaf 109411541508227)))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 40133852209157) (leaf 22541666230281))) (.fork (.fork (leaf 40134926082057) (leaf 84122371432581)) (.fork (leaf 92919001325701) (leaf 110512261243017))))) (.fork (.fork (.fork (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932)) (.fork (leaf 1138699) (leaf 41232558546947))) (.fork (.fork (leaf 41233498071043) (leaf 41234571812867)) (.fork (leaf 111609893707907) (leaf 111610027925635)))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (leaf 81000834017453136196747268))) (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 95118293082253) (leaf 112711552868493))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 95118293049477) (leaf 112711552835717)) (.fork (leaf 112711552966797) (leaf 1171471))) (.fork (.fork (leaf 25840603766799) (leaf 96217938927759)) (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)))) (.fork (.fork (.fork (leaf 7600842271574514024582) (leaf 82208726765350394861289480)) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))) (.fork (.fork (leaf 114908697059469) (leaf 97316511015049)) (.fork (leaf 114908697059465) (leaf 114909770817679))))) (.fork (.fork (.fork (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)) (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316))) (.fork (.fork (leaf 7674638256168252833928) (leaf 1204243)) (.fork (leaf 12645793161219) (leaf 14844816416771)))) (.fork (.fork (.fork (leaf 14844950634499) (leaf 83023128322179)) (.fork (leaf 85222151577731) (leaf 98416291111043))) (.fork (.fork (leaf 116008477155459) (leaf 85222285795459)) (.fork (leaf 116008611373187) (leaf 98416693764227))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 116008879808643) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (leaf 46730922074117))) (.fork (.fork (leaf 83417800140907063963435012) (leaf 86321931657363)) (.fork (leaf 99516071190675) (leaf 117108257235091)))) (.fork (.fork (.fork (leaf 99516339626131) (leaf 117108525670547)) (.fork (leaf 117110136283283) (leaf 86321931657349))) (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (leaf 117108257235077))))) (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 99516339626117)) (.fork (leaf 117108525670533) (leaf 117110136348821))) (.fork (.fork (leaf 117110136283269) (leaf 1237015)) (.fork (leaf 17044108140563) (leaf 84023517546404981246148614)))) (.fork (.fork (.fork (leaf 87421443301523) (leaf 100615582834835)) (.fork (leaf 118207768879251) (leaf 100615985504407))) (.fork (.fork (leaf 118208171548823) (leaf 118209782161559)) (.fork (leaf 100615985488019) (.fork (leaf 118209782145171) (leaf 118209782210711)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7895918115861830975622) (leaf 1253401)) (.fork (leaf 31338296188951) (leaf 48932092846103))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (.fork (leaf 119307280507029) (leaf 101715631349911)) (.fork (leaf 119307817394327) (leaf 101715094462601))) (.fork (.fork (leaf 119309428007063) (leaf 101715094446217)) (.fork (leaf 119307280490633) (leaf 6789122479188201341064))))) (.fork (.fork (.fork (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596)) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584))) (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 32437673615379) (leaf 50031738740763)))) (.fork (.fork (.fork (leaf 85232590831888008332066826) (leaf 87421711769747)) (.fork (leaf 102815008792731) (leaf 120407194837147))) (.fork (.fork (leaf 102814874558611) (leaf 120407060603027)) (.fork (leaf 120409073885339) (leaf 102815008776339))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 120407194820755) (leaf 120409073901723)) (.fork (leaf 120409073868947) (leaf 8043618172539877081226))) (.fork (.fork (leaf 88521223397517) (leaf 103914654638235)) (.fork (leaf 121506840682651) (leaf 86322065875085)))) (.fork (.fork (.fork (leaf 103914386186389) (leaf 121506572230805)) (.fork (leaf 103914386186381) (leaf 121506572230797))) (.fork (.fork (leaf 121508719730843) (leaf 103914386137229)) (.fork (leaf 121506572181645) (leaf 121508719730837))))) (.fork (.fork (.fork (.fork (leaf 6936696433977169445004) (leaf 8117288054694580748428)) (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724))) (.fork (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572)) (.fork (leaf 1302559) (leaf 17044242358287)))) (.fork (.fork (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798350)) (.fork (leaf 86441664369572614550765582) (leaf 105014166282395))) (.fork (.fork (leaf 122606352326807) (leaf 87421577519247)) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 105014031999119) (leaf 122606218043535)) (.fork (leaf 122608365592719) (leaf 7010483411371519295630))) (.fork (.fork (leaf 8191075032088930599054) (leaf 8191210140627843072142)) (.fork (leaf 8191210140077751713934) (leaf 1318945)))) (.fork (.fork (.fork (leaf 18144022437905) (leaf 35736342749209)) (.fork (leaf 53328528793625) (leaf 35736342749201))) (.fork (.fork (leaf 53328528793617) (leaf 53330676293663)) (.fork (leaf 35736342700049) (leaf 53330676293657))))) (.fork (.fork (.fork (.fork (leaf 53330676293649) (leaf 88521357631641)) (.fork (leaf 88521357631633) (leaf 88521357598865))) (.fork (.fork (leaf 88521223381137) (leaf 8265006124671624741008)) (.fork (leaf 23641983311875) (leaf 91820295217283)))) (.fork (.fork (.fork (leaf 94019318472835) (leaf 98417364983939)) (.fork (leaf 124805644050563) (leaf 94019452690563))) (.fork (.fork (leaf 98417499201667) (leaf 124805778268291)) (.fork (leaf 124806046703747) (leaf 8338730055520019054755))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 55528088969251)) (.fork (leaf 55528088969221) (leaf 95119098552483))) (.fork (.fork (leaf 99517145063587) (leaf 125905424130211)) (.fork (leaf 99517413499043) (leaf 125905692565667)))) (.fork (.fork (.fork (leaf 125906229436579) (leaf 99517413531813)) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (leaf 99517413499013))))) (.fork (.fork (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 125906229436549) (leaf 6641602578041397330052))) (.fork (.fork (leaf 8412526040113757855906) (leaf 8412490009117514285188)) (.fork (leaf 8412526037914533249156) (leaf 8412526040113757855876)))) (.fork (.fork (.fork (leaf 1368103) (leaf 25841275035683)) (.fork (leaf 56628003282983) (leaf 100616656707747))) (.fork (.fork (leaf 100617059377319) (leaf 127005875314855)) (.fork (leaf 100617059360931) (.fork (leaf 127005875298467) (leaf 127005875364007)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8486285992611741450374) (leaf 1384489)) (.fork (leaf 31338833174565) (leaf 31338833174537))) (.fork (.fork (leaf 57728185999399) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (leaf 89464347826477860678582280)))) (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 101716168335525)) (.fork (leaf 92919941079177) (leaf 128104447402149))) (.fork (.fork (leaf 101716705222823) (leaf 101716168335497)) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428))))) (.fork (.fork (.fork (.fork (leaf 8560081976655523119240) (leaf 8560118009301034123400)) (.fork (leaf 8560118009301034107016) (leaf 1400875))) (.fork (.fork (leaf 32438747488291) (leaf 90068884478223274941366282)) (.fork (leaf 96218878664867) (leaf 102816082665643)))) (.fork (.fork (.fork (leaf 129204361732267) (leaf 102815948431523)) (.fork (leaf 129204227498147) (leaf 129205167038635))) (.fork (.fork (leaf 102816082649251) (leaf 129205167055019)) (.fork (leaf 129205167022243) (leaf 6862972516324592599178))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8633859947400709554314) (leaf 8633913990596238000266)) (.fork (leaf 8633913991695749628042) (leaf 97318390292645))) (.fork (.fork (leaf 103915728511147) (leaf 130304007577771)) (.fork (leaf 103915460059301) (leaf 95119232770189)))) (.fork (.fork (.fork (leaf 130303739125925) (leaf 130304812884139)) (.fork (leaf 130303739125901) (leaf 103915728511141))) (.fork (.fork (leaf 130304007577765) (leaf 103915460010125)) (.fork (leaf 130304812884133) (leaf 130303739076749))))) (.fork (.fork (.fork (.fork (leaf 130304812884109) (leaf 6936768500368374268044)) (.fork (leaf 8707709976289488486564) (leaf 8707655931444491223180))) (.fork (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132)) (.fork (leaf 8707709976289488437388) (leaf 1433647)))) (.fork (.fork (.fork (leaf 61026184060971) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169870) (leaf 97318524510375))) (.fork (.fork (leaf 131403519221927) (leaf 105015105904807)) (.fork (leaf 96218744414351) (.fork (leaf 131403384971431) (leaf 105015105904783)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)) (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726))) (.fork (.fork (leaf 8781505959783715618958) (leaf 1450033)) (.fork (leaf 35737416622121) (leaf 26941189333009)))) (.fork (.fork (.fork (leaf 35737416622097) (leaf 35737416572945)) (.fork (leaf 97318524526761) (leaf 97318524526737))) (.fork (.fork (leaf 132503030849709) (leaf 132503030849681)) (.fork (leaf 97318390276241) (leaf 132503030833321))))) (.fork (.fork (.fork (.fork (leaf 132503030833297) (leaf 63225878437923)) (.fork (leaf 63225878437907) (leaf 133602945179827))) (.fork (.fork (leaf 133603213615283) (leaf 133602810945699)) (.fork (leaf 133602810945683) (leaf 133603213631667)))) (.fork (.fork (.fork (leaf 133602945163427) (leaf 133602945163411)) (.fork (leaf 133603213598883) (leaf 133603213598867))) (.fork (.fork (leaf 99517816152213) (leaf 103916265447589)) (.fork (leaf 101716973625493) (leaf 6936804533563976614036))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)) (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012))) (.fork (.fork (leaf 9002857885867424645268) (leaf 1499191)) (.fork (leaf 105015777091751) (leaf 105015777091735)))) (.fork (.fork (.fork (leaf 135802505339063) (leaf 105015642841255)) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158))) (.fork (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630))))) (.fork (.fork (.fork (.fork (leaf 1515577) (leaf 35737953443865)) (.fork (leaf 101717107974313) (leaf 101717107974297))) (.fork (.fork (leaf 136901614297269) (leaf 101717107875993)) (.fork (leaf 136901614297257) (leaf 136901614297241)))) (.fork (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136901614280857) (leaf 136901614182553))) (.fork (.fork (leaf 9150449853405299277976) (leaf 1531963)) (.fork (leaf 94902964506261946789871642) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 94905178124558541550600218) (leaf 103916399583387)) (.fork (leaf 105015911211163) (leaf 102816351084699))) (.fork (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)))) (.fork (.fork (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)) (.fork (leaf 1548349) (leaf 68723839311931))) (.fork (.fork (leaf 103916399665325) (leaf 103916399665309)) (.fork (leaf 139100906021045) (leaf 103916399599773))))) (.fork (.fork (.fork (.fork (leaf 139100906021021) (leaf 103915996946589)) (.fork (leaf 139100905971885) (leaf 139100905971869))) (.fork (.fork (leaf 139100905906333) (leaf 1564735)) (.fork (leaf 35738356244527) (leaf 35738356244511)))) (.fork (.fork (.fork (leaf 69823350956091) (leaf 35738356146207)) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (.fork (leaf 69823216607263) (leaf 105015911309487)) (.fork (leaf 105015911309471) (leaf 140200551866551))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 105015911243935) (leaf 140200551866543)) (.fork (leaf 140200551866527) (leaf 105015642808479))) (.fork (.fork (leaf 140200551833775) (leaf 140200551833759)) (.fork (leaf 140200551768223) (leaf 9371810785588751483038)))) (.fork (.fork (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)) (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160))) (.fork (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)) (.fork (leaf 1613893) (leaf 55531042054213))))) (.fork (.fork (.fork (.fork (leaf 55530236715013) (leaf 55531042021381)) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (leaf 125908377247941)))) (.fork (.fork (.fork (leaf 117111747289221) (leaf 125907840311429)) (.fork (leaf 125908377182341) (leaf 7822338331541218279556))) (.fork (.fork (leaf 8412634141899923931268) (leaf 70)) (.fork (leaf 198) (.fork (leaf 4899528711) (leaf 5839052807)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)) (.fork (leaf 13893181639) (leaf 14430052551))) (.fork (.fork (leaf 15503794375) (leaf 13490512007)) (.fork (leaf 14430101703) (leaf 15503843527)))) (.fork (.fork (.fork (leaf 15503909063) (leaf 14430036103)) (.fork (leaf 15503777927) (leaf 69521130762156212991049862))) (.fork (.fork (leaf 57729796874311) (leaf 114912455614661)) (.fork (leaf 119310502125765) (leaf 128106595147973))))) (.fork (.fork (.fork (.fork (leaf 110514274869385) (leaf 119311039013063)) (.fork (leaf 114912455614601) (leaf 128107668906183))) (.fork (.fork (leaf 119310502125705) (leaf 128106595147913)) (.fork (leaf 8560262142083443753096) (leaf 74)))) (.fork (.fork (.fork (leaf 202) (leaf 817072465783336024931681452042)) (.fork (leaf 13893214411) (leaf 14698520779))) (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 15772278987) (leaf 15772377291))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (leaf 1679437))) (.fork (.fork (leaf 51132727140427) (leaf 59928820162635)) (.fork (leaf 44535388921869) (leaf 59929625469003)))) (.fork (.fork (.fork (leaf 114912724082885) (leaf 121510062301387)) (.fork (leaf 121509793849541) (leaf 130305886871749))) (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 121509793849485) (leaf 130305886871693))))) (.fork (.fork (.fork (.fork (leaf 8707854109071898083468) (leaf 44535523139655)) (.fork (leaf 52232104534087) (leaf 61028197556295))) (.fork (.fork (leaf 43435743043599) (leaf 114912858300615)) (.fork (leaf 122609439695047) (leaf 131405532717255)))) (.fork (.fork (.fork (leaf 113813078204559) (leaf 1712209)) (.fork (leaf 53331750395921) (leaf 53331750363153))) (.fork (.fork (leaf 132505178579145) (leaf 132505178579089)) (.fork (leaf 8855446076609906966728) (.fork (leaf 8265082710607389065360) (leaf 1728595)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (leaf 133605361377491))) (.fork (.fork (leaf 133605092909203) (leaf 133605361344659)) (.fork (leaf 8043744303020015894674) (leaf 48933972254741)))) (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762974726248130400632852)) (.fork (leaf 102762974726246480931749908) (leaf 121510330671253))) (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108))))) (.fork (.fork (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 119311441748167) (leaf 122610110881991))) (.fork (.fork (leaf 119311441649815) (leaf 122609976631495)) (.fork (leaf 118211661586583) (leaf 122609976533143)))) (.fork (.fork (.fork (leaf 135804116066455) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (leaf 53332287348821))) (.fork (.fork (leaf 53332287348761) (leaf 53332287332425)) (.fork (leaf 53332287332377) (leaf 53332287234073))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136903762043033) (leaf 136903762026697))) (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136903761928345) (leaf 9150593986187843240136)))) (.fork (.fork (.fork (leaf 8265118743802991411352) (leaf 9150593986187843141784)) (.fork (leaf 104576584825608357357961242) (leaf 122610379350219))) (.fork (.fork (leaf 121510733439179) (leaf 121510733373595)) (.fork (leaf 122610245066955) (leaf 138003676356811))))) (.fork (.fork (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 138003407790235) (leaf 9224371956933029675162))) (.fork (.fork (leaf 1810525) (leaf 68725987057755)) (.fork (leaf 68725987057749) (leaf 68725987057741)))) (.fork (.fork (.fork (leaf 121510733455517) (leaf 139103053766813)) (.fork (leaf 121510330736797) (leaf 139103053717661))) (.fork (.fork (leaf 139103053652125) (leaf 9298167940976811344076)) (.fork (leaf 1826911) (.fork (leaf 69825498701915) (leaf 69825498701911)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69825498701855) (leaf 69825364451359)) (.fork (leaf 69825364418591) (leaf 140202699612375))) (.fork (.fork (leaf 122610245099679) (leaf 140202699612319)) (.fork (leaf 140202699579551) (leaf 9371954918371161194702)))) (.fork (.fork (.fork (leaf 8265145767599913156766) (leaf 9371954918371161129118)) (.fork (leaf 9371954918370892693662) (leaf 106390194929471084095537184))) (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 63228831637603) (leaf 133606166798563))))) (.fork (.fork (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 133606166782115) (leaf 133606435217571))) (.fork (.fork (leaf 8634112179769926238370) (leaf 1876069)) (.fork (leaf 59930430971941) (leaf 107598678058756990325784612)))) (.fork (.fork (.fork (leaf 107598678076771388835266596) (leaf 128108474179749)) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))) (.fork (.fork (leaf 8707908163813707907236) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (leaf 1892455))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 65428391780423) (leaf 61029808136231)) (.fork (leaf 108203214782563847118798886) (leaf 128108608643271))) (.fork (.fork (leaf 128108608413863) (leaf 131407143526599)) (.fork (leaf 127008828350631) (leaf 135805726941383)))) (.fork (.fork (.fork (leaf 131407143297191) (leaf 135805189808295)) (.fork (leaf 9076870068535266394278) (leaf 57731273498665))) (.fork (.fork (leaf 57731139051561) (leaf 132506789404901)) (.fork (leaf 136904835916005) (leaf 136905372803303))))) (.fork (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136905372803273) (leaf 136905372803241)))) (.fork (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 8855486620552901755048) (leaf 9150634525732254580904))) (.fork (.fork (leaf 61030211084363) (leaf 59930564976683)) (.fork (leaf 61030076604459) (.fork (leaf 130307900334283) (leaf 130307900137643)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131407411962059) (leaf 131407411765419)) (.fork (leaf 129207851638955) (leaf 138004481532075))) (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 68726792478821) (leaf 68726792429645)))) (.fork (.fork (.fork (leaf 110016382146554406048989228) (leaf 110016824881924623630434348)) (.fork (leaf 132507057873125) (leaf 132507057873069))) (.fork (.fork (leaf 130307900350637) (leaf 139104127639725)) (.fork (leaf 132507057823949) (leaf 132507057823917))))) (.fork (.fork (.fork (.fork (leaf 139104396091597) (leaf 139104396091565)) (.fork (leaf 132507057627309) (leaf 139104127590573))) (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084)))) (.fork (.fork (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140)) (.fork (leaf 9298240007367613317292) (leaf 1957999))) (.fork (.fork (leaf 69826438324271) (leaf 69826438291503)) (.fork (leaf 110620845065368920025317422) (leaf 132507192090855))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140203907735787) (leaf 132507192090799)) (.fork (leaf 140203907735783) (leaf 132507192058031))) (.fork (.fork (leaf 140203907735727) (leaf 140203773485231)) (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462)))) (.fork (.fork (.fork (leaf 9372026984762097385646) (leaf 9372022478413690945710)) (.fork (leaf 141303419363565) (leaf 141303419363561))) (.fork (.fork (leaf 141303419363537) (leaf 141303419363505)) (.fork (leaf 141303419347177) (leaf 141303419347153))))) (.fork (.fork (.fork (.fork (leaf 141303419314385) (leaf 141303419314353)) (.fork (leaf 141303419117745) (leaf 8892402629997261095088))) (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (leaf 8255348851)))) (.fork (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (leaf 7986896979))) (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (.fork (leaf 8255332403) (leaf 916112505662633731795905560626)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (leaf 16443662547))) (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880275) (leaf 16577880243)))) (.fork (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (leaf 16309313747))) (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (leaf 2007157))))) (.fork (.fork (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 64329148571733) (leaf 139104933028083))) (.fork (.fork (leaf 136905641320677) (leaf 136905641320661)) (.fork (leaf 136905641320629) (leaf 139104664576229)))) (.fork (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 134706483732693) (leaf 134706483732661))) (.fork (.fork (leaf 134706483601589) (leaf 9298276040562678857908)) (.fork (leaf 2023543) (leaf 69826975260775))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69826975260759) (leaf 136905775538407)) (.fork (leaf 136905775538391) (leaf 136905775538359))) (.fork (.fork (leaf 140204310421719) (leaf 140204310421687)) (.fork (leaf 135805995376823) (leaf 135805995245751)))) (.fork (.fork (.fork (leaf 141303956283625) (leaf 141303956283609)) (.fork (leaf 141303956185305) (leaf 141303956185273))) (.fork (.fork (leaf 9187586568371679461560) (leaf 2056315)) (.fork (leaf 69827377979507) (leaf 68727732068411))))) (.fork (.fork (.fork (.fork (leaf 69827243696187) (leaf 67627683373115)) (.fork (leaf 140204713140467) (leaf 139105067229419))) (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 140204578857195) (leaf 140204578857179)))) (.fork (.fork (.fork (leaf 140204578857147) (leaf 138005018665147)) (.fork (leaf 138005018534075) (leaf 9372081034554964132026))) (.fork (.fork (leaf 2072701) (leaf 114852675792889672658419804)) (.fork (leaf 114852675792889672658419772) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304224719085)) (.fork (leaf 141304224719069) (leaf 9335178535360133824700))) (.fork (.fork (leaf 2089087) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)))) (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 141304358985967)) (.fork (leaf 141304358985919) (leaf 141304358887647))) (.fork (.fork (leaf 141304358887615) (leaf 141304358756543)) (.fork (leaf 9408965512754617893054) (leaf 2105473))))) (.fork (.fork (.fork (.fork (leaf 70927023841345) (leaf 70927023611969)) (.fork (leaf 70926889394241) (leaf 141304359002361))) (.fork (.fork (leaf 141304359002353) (leaf 141304358969585)) (.fork (leaf 141304224751857) (leaf 9482770506747171700960)))) (.fork (.fork (.fork (leaf 9482770506747171569856) (leaf 9482770506746634698944)) (.fork (leaf 9482770504547611443392) (leaf 9482761497348356702400))) (.fork (.fork (leaf 3162371) (leaf 3187075)) (.fork (leaf 3195139) (leaf 3227907))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3252619) (leaf 3260675)) (.fork (leaf 3285391) (leaf 3416479))) (.fork (.fork (leaf 3482023) (leaf 3514795)) (.fork (leaf 3547567) (leaf 3178765)))) (.fork (.fork (.fork (leaf 3326221) (leaf 3457297)) (.fork (leaf 3277077) (leaf 3277079))) (.fork (.fork (leaf 3326231) (leaf 3408153)) (.fork (leaf 3424537) (leaf 3490073))))) (.fork (.fork (.fork (.fork (leaf 3326235) (leaf 3359007)) (.fork (leaf 3408159) (leaf 3473695))) (.fork (.fork (leaf 3490079) (leaf 3522847)) (.fork (leaf 3424553) (leaf 3506473)))) (.fork (.fork (.fork (leaf 3195179) (leaf 3326251)) (.fork (leaf 3359023) (leaf 3457327))) (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3522875) (.fork (leaf 3350935) (leaf 3375425)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3408193) (leaf 3440961)) (.fork (leaf 3473729) (leaf 3506497))) (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3211591) (leaf 3227975)))) (.fork (.fork (.fork (leaf 3260743) (leaf 3342663)) (.fork (leaf 3162443) (leaf 3195211))) (.fork (.fork (leaf 3244363) (leaf 3293515)) (.fork (leaf 3342667) (leaf 3391829))))) (.fork (.fork (.fork (.fork (leaf 3391835) (leaf 3318163)) (.fork (leaf 3375457) (leaf 3408225))) (.fork (.fork (leaf 3473761) (leaf 3490145)) (.fork (leaf 3514795) (leaf 3539297)))) (.fork (.fork (.fork (leaf 3391845) (leaf 3539303)) (.fork (leaf 3195245) (leaf 3309933))) (.fork (.fork (leaf 3211631) (leaf 3244399)) (.fork (leaf 3285391) (leaf 3482023))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3391859) (leaf 3252619)) (.fork (leaf 3449251) (leaf 3187075))) (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (leaf 3416479)))) (.fork (.fork (.fork (leaf 3473789) (leaf 3539325)) (.fork (leaf 3359103) (leaf 3383707))) (.fork (.fork (leaf 3408255) (leaf 3473791)) (.fork (leaf 3506559) (leaf 3539327))))) (.fork (.fork (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 1138695) (leaf 1105931))) (.fork (.fork (leaf 1138823) (leaf 9664782352)) (.fork (leaf 10200743943) (leaf 10201653272)))) (.fork (.fork (.fork (leaf 10603446279) (leaf 10604306462)) (.fork (leaf 11543085063) (leaf 11543830572))) (.fork (.fork (leaf 11678048302) (leaf 12080021511)) (.fork (leaf 12080701492) (.fork (leaf 12482723847) (leaf 12483354682)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1105999) (leaf 1695879)) (.fork (leaf 14227767303) (leaf 14228185172))) (.fork (.fork (leaf 15033171975) (leaf 15033491552)) (.fork (leaf 15301927012) (leaf 16107044871)))) (.fork (.fork (.fork (leaf 16107233392) (leaf 16643981319)) (.fork (leaf 16644104312) (leaf 16912449543))) (.fork (.fork (leaf 16912539772) (leaf 17046683655)) (.fork (leaf 17046757502) (leaf 9664815120))))) (.fork (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 10603446283) (leaf 10604339230))) (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11678081070) (leaf 12080021515)))) (.fork (.fork (.fork (leaf 12080734260) (leaf 12482723851)) (.fork (leaf 12483387450) (leaf 1695883))) (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 15033171979) (leaf 15033524320))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15301959780) (leaf 16107044875)) (.fork (leaf 16107266160) (leaf 16643981323))) (.fork (.fork (leaf 16644137080) (leaf 16912449547)) (.fork (leaf 16912572540) (leaf 17046683659)))) (.fork (.fork (.fork (leaf 17046790270) (leaf 94567664025616)) (.fork (leaf 95667175669776) (leaf 98965710602256))) (.fork (.fork (leaf 13892714512) (leaf 136349106503696)) (.fork (leaf 138548129792016) (leaf 86871619387416))))) (.fork (.fork (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (leaf 102264782405656))) (.fork (.fork (leaf 10201194520) (leaf 13892780056)) (.fork (leaf 116558433779736) (leaf 123155503644696)))) (.fork (.fork (.fork (leaf 131951596797976) (leaf 136349643374616)) (.fork (leaf 138548666662936) (leaf 139648178307096))) (.fork (.fork (leaf 94568603549726) (leaf 95668115193886)) (.fork (leaf 98966650126366) (.fork (leaf 10603847710) (leaf 13892829214)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136350046027806) (leaf 139648580960286)) (.fork (leaf 95669054717996) (leaf 98967589650476))) (.fork (.fork (leaf 102266124582956) (leaf 11543371820)) (.fork (leaf 13892943916) (leaf 116559775957036)))) (.fork (.fork (.fork (leaf 123156845821996) (leaf 125355869110316)) (.fork (leaf 131952938975276) (leaf 136350985551916))) (.fork (.fork (leaf 138550008840236) (leaf 139649520484396)) (.fork (leaf 98967723868206) (leaf 102266258800686))))) (.fork (.fork (.fork (.fork (leaf 123156980039726) (leaf 136351119769646)) (.fork (leaf 138550143057966) (leaf 139649654702126))) (.fork (.fork (leaf 102266661453876) (leaf 12080242740)) (.fork (leaf 13893009460) (leaf 116560312827956)))) (.fork (.fork (.fork (leaf 123157382692916) (leaf 125356405981236)) (.fork (leaf 131953475846196) (leaf 136351522422836))) (.fork (.fork (leaf 138550545711156) (leaf 139650057355316)) (.fork (leaf 12482895930) (leaf 13893058618))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 116560715481146) (leaf 123157785346106)) (.fork (leaf 125356808634426) (leaf 131953878499386))) (.fork (.fork (leaf 136351925076026) (leaf 139650460008506)) (.fork (leaf 14227767375) (leaf 14228774996)))) (.fork (.fork (.fork (leaf 15033172047) (leaf 15034081376)) (.fork (leaf 15302516836) (leaf 16107044943))) (.fork (.fork (leaf 16107823216) (leaf 16643981391)) (.fork (leaf 16644694136) (leaf 16912449615))))) (.fork (.fork (.fork (.fork (leaf 16913129596) (leaf 17046683727)) (.fork (leaf 17047347326) (leaf 125358553464916))) (.fork (.fork (leaf 136353669906516) (leaf 139652204838996)) (.fork (leaf 136354475212896) (leaf 138553498501216)))) (.fork (.fork (.fork (leaf 139653010145376) (leaf 131956697071716)) (.fork (leaf 136354743648356) (leaf 139653278580836))) (.fork (.fork (leaf 136355548954736) (leaf 138554572243056)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.upC 0 0 [8, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩,⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 0 [1, 11, 35] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩,⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 1, 13] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 13, 21] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 5 1 [1, 13, 21] (by decide)),(m.upC 5 1 [1, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩⟩,⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.upC 7 1 [6, 5, 39] (by decide)),(m.upC 7 1 [6, 3, 23] (by decide))⟩,⟨(m.upC 7 1 [6, 3, 39] (by decide)),(m.upC 7 1 [6, 15, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩,⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 24] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),(m.upC 9 0 [11, 1, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)),(m.upC 9 1 [8, 11, 13] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 13, 25] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [13, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [13, 1, 41] (by decide)),(m.upC 9 1 [13, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.upC 11 0 [10, 15, 27] (by decide)),(m.upC 11 0 [10, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [10, 9, 43] (by decide)),(m.upC 11 1 [10, 15, 27] (by decide))⟩,⟨(m.upC 11 1 [10, 15, 43] (by decide)),(m.upC 11 1 [10, 3, 27] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 27, 43] (by decide)),(m.upC 11 1 [9, 3, 27] (by decide))⟩,⟨(m.upC 11 1 [9, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 28] (by decide)),(m.upC 12 1 [13, 14, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 8, 28] (by decide)),(m.upC 12 1 [13, 8, 44] (by decide))⟩,⟨(m.upC 12 1 [13, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [12, 15, 5] (by decide)),(m.upC 13 1 [12, 15, 29] (by decide))⟩,⟨(m.upC 13 1 [12, 15, 45] (by decide)),(m.upC 13 1 [12, 9, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 13 1 [12, 9, 29] (by decide)),(m.upC 13 1 [12, 9, 45] (by decide))⟩,⟨(m.upC 13 1 [12, 5, 29] (by decide)),(m.upC 13 1 [12, 5, 45] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [12, 29, 45] (by decide)),(m.upC 13 1 [9, 5, 29] (by decide))⟩,⟨(m.upC 13 1 [9, 5, 45] (by decide)),(m.upC 13 1 [9, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),(m.upC 14 0 [12, 10, 6] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 30] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [15, 10, 46] (by decide)),(m.upC 14 1 [12, 10, 6] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 46] (by decide)),⟨(m.upC 14 1 [12, 6, 30] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 14 1 [10, 6, 30] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩,⟨(m.upC 14 1 [6, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 7, 47] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 13, 11] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 7] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [13, 11, 7] (by decide)),(m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))⟩,⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 24, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 0, 48] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [18, 24, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 1] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)),(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 22] (by decide))⟩,⟨(m.upC 18 0 [19, 22, 50] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 26] (by decide)),⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩,⟨(m.upC 19 0 [18, 17, 27] (by decide)),(m.upC 19 0 [18, 27, 3] (by decide))⟩⟩,⟨⟨(m.upC 19 0 [18, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.upC 19 1 [18, 17, 27] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 3] (by decide)),(m.upC 19 1 [18, 17, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 23, 27] (by decide)),(m.upC 19 1 [18, 27, 3] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩,⟨⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 52] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.upC 21 1 [20, 23, 17] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 23, 29] (by decide)),(m.upC 21 1 [20, 23, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [20, 17, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [20, 29, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 5, 53] (by decide)),(m.upC 21 1 [23, 17, 29] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [23, 17, 53] (by decide)),(m.upC 21 1 [17, 29, 5] (by decide))⟩,⟨(m.upC 21 1 [17, 29, 53] (by decide)),(m.upC 21 1 [17, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 21 1 [29, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 22 0 [23, 20, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [20, 18, 30] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 6] (by decide)),⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.upC 22 1 [20, 30, 6] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 19, 31] (by decide)),(m.upC 23 0 [22, 19, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [19, 31, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 19] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [24, 17, 9] (by decide)),(m.upC 25 1 [27, 29, 17] (by decide))⟩,⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩,⟨(m.upC 26 1 [27, 30, 18] (by decide)),(m.upC 26 1 [27, 30, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 26 1 [27, 30, 58] (by decide)),(m.upC 26 1 [24, 30, 18] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [31, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩⟩,⟨⟨(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.upC 28 1 [29, 20, 12] (by decide))⟩,⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.upC 28 1 [24, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.upC 29 1 [28, 25, 13] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [28, 21, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 1 [28, 13, 61] (by decide)),(m.upC 29 1 [25, 21, 13] (by decide))⟩,⟨(m.upC 29 1 [25, 21, 61] (by decide)),(m.upC 29 1 [25, 13, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩,⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 0 [35, 49, 1] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩,⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [38, 52] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 0 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.upC 39 0 [37, 47, 7] (by decide)),(m.upC 39 0 [35, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.sepC 40 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩,⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.upC 41 0 [43, 33, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 47] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩,⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [36, 60, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩,⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.upC 45 1 [41, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩,⟨(m.sepC 46 (by decide)),⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩⟩,⟨⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩,⟨(m.upC 49 0 [51, 53, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [51, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 50 0 [54, 58, 34] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩,⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [48, 34, 18] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.upC 51 0 [50, 49, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 0 [54, 36, 20] (by decide)),⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩,⟨⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 63] (by decide)),(m.upC 55 1 [54, 51, 63] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 63, 39] (by decide)),(m.upC 55 1 [54, 63, 23] (by decide))⟩,⟨(m.upC 55 1 [53, 51, 63] (by decide)),(m.upC 55 1 [53, 63, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 55 1 [51, 63, 39] (by decide)),(m.upC 55 1 [51, 63, 23] (by decide))⟩,⟨(m.upC 55 1 [63, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩,⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),⟨(m.upC 56 0 [60, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))⟩,⟨(m.sepC 58 (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 59 1 [57, 63, 51] (by decide)),(m.upC 59 1 [57, 63, 43] (by decide))⟩,⟨(m.upC 59 1 [63, 51, 43] (by decide)),(m.upC 59 1 [63, 51, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩,⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))⟩⟩,⟨⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [63, 57, 53] (by decide))⟩,⟨(m.upC 61 1 [63, 57, 45] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [63, 60, 54] (by decide))⟩,⟨(m.upC 62 1 [63, 60, 30] (by decide)),(m.upC 62 1 [63, 54, 46] (by decide))⟩⟩,⟨⟨(m.upC 62 1 [63, 54, 30] (by decide)),(m.upC 62 1 [63, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 1 [62, 61, 59] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [62, 61, 55] (by decide)),(m.upC 63 1 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 1 [61, 59, 55] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide)),(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))⟩,⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)),(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 5 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 5 5 (by decide)),(m.bitC 7 3 (by decide))⟩,⟨(m.bitC 9 3 (by decide)),(m.bitC 10 3 (by decide))⟩⟩,⟨⟨(m.bitC 10 5 (by decide)),(m.bitC 11 1 (by decide))⟩,⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 12 5 (by decide)),(m.bitC 14 0 (by decide))⟩,⟨(m.bitC 14 1 (by decide)),(m.bitC 14 3 (by decide))⟩⟩,⟨⟨(m.bitC 14 4 (by decide)),(m.bitC 14 5 (by decide))⟩,⟨(m.bitC 19 2 (by decide)),(m.bitC 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 20 1 (by decide)),(m.bitC 20 5 (by decide))⟩,⟨(m.bitC 22 0 (by decide)),(m.bitC 22 3 (by decide))⟩⟩,⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩,⟨(m.bitC 28 5 (by decide)),⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩,⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩⟩,⟨⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 34 3 (by decide)),(m.bitC 34 5 (by decide))⟩,⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩,⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 36 4 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),(m.bitC 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 44 1 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩⟩,⟨⟨(m.bitC 47 3 (by decide)),(m.bitC 47 4 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.bitC 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 50 5 (by decide))⟩,⟨(m.bitC 53 1 (by decide)),(m.bitC 53 4 (by decide))⟩⟩,⟨⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 56 1 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩,⟨⟨(m.bitC 62 1 (by decide)),(m.bitC 62 3 (by decide))⟩,⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩,⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩,⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 25 0 (by decide))⟩,⟨(m.pairC 2 1 25 0 (by decide)),⟨(m.pairC 2 0 28 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩,⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩,⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩,⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩,⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩,⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩,⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 0 28 0 (by decide))⟩,⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩,⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩,⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩,⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 21 0 (by decide))⟩,⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩,⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩,⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 25 0 (by decide)),⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩,⟨(m.pairC 21 0 22 0 (by decide)),(m.pairC 21 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 28 0 (by decide)),(m.pairC 21 0 38 0 (by decide))⟩,⟨(m.pairC 21 0 38 1 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩,⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩,⟨(m.pairC 22 0 25 0 (by decide)),(m.pairC 22 0 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩,⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 28 0 (by decide)),(m.pairC 25 0 38 0 (by decide))⟩,⟨(m.pairC 25 0 38 1 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 47 0 (by decide)),(m.pairC 25 0 49 0 (by decide))⟩,⟨(m.pairC 25 0 55 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩,⟨(m.pairC 28 0 38 0 (by decide)),(m.pairC 28 0 38 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩,⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 59 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩,⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩,⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩,⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩,⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩,⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩,⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,9395867651,36243148804,37316890629,39464374278,43759341575,39464439816,43759407113,39464570890,43759538187,43759800332,46182978195470,81369497767951,151738241945616,310099059052561,327691245096978,362875617185811,433244361363476,327692318838805,362876690927638,433245435105303,362878838411288,433247582588953,433251877556250,50583172648989,59379265671198,59379802542111,332092513292320,340888606314529,393665164447778,464033908625443,340889143185444,464034445496357,393666775060518,464035519238183,94567933251624,367281180872745,376077273894954,393669459939371,499222576205868,376077810765869,393669996810286,499223113076783,499224186818608,19596021809,23354118194,27649085491,55572729909,57720213558,62015180855,53959954488,57720410169,62015377466,62015639611,57718050876,62013018173,230919187501119,459649822396480,477242008440897,512426380529730,442056560644163,477244156055620,459649820430405,512430675628102,477242006474823,512426378563656,398961164933269543421546570,55572861003,58794086476,63089053773,55033827406,63089119311,63089512528,63086891089,34536232497912903700563,204530908565588,239715280654421,178141553659990,239718501879895,459650896138328,486040249208921,486039175204954,521223547293787,450852653797468,521227842523229,486039173369950,521223545458783,21745864801,25503961187,29798928485,21206896743,56109797481,64162861165,32174977212080062009456,477245766996081,490440443531378,477245765030003,490439906529396,472846644777077,490439904563318,543216462696567,490441517404280,486042933760121,486042931925114,490440980271227,552014705430652,490440978436221,481642737930366,552013629591679,34536448719079703908480,261713567125633,244119231500418,512434434576515,512434432610436,525628574109829,508035312357510,543222907768967,525628572143752,543220758188169,244120844341386,239722258862219,244120305373324,521231601340557,521231599505550,525629647851663,525629646016656,516831405510801,552017925083282,31947657363,33021399188,31408623765,33021464726,31947067543,31946543256,31945494681,33020809370,33020285083,3664450022650534889795930886301,66311590046,67385331871,65774129312,65773605025,65772556450,67385397411,66310475940,66309427365,67384742054,67384217767,67383169192,60941766825,60940718250,56645750955,302267762492004626020765868,274909317206189,274909316681902,257312835670191,556419732115632,547622564827313,547622564303026,547622563254451,556418657849524,556418657325237,556418656276662,538822176313527,538822175264952,538817880297657,279307900653754,279307900129467,547623101763772,547623101239485,547623100190910,560817240772799,560817239724224,543220758712513,543216463745218,279309511921859,274910926442692,279308972953797,270504289996998,560818852565191,556420268658888,556420268134601,556420267086026,560818315169995,560818314645708,560818313597133,552017925607630,552013630640335,218839483159155665702949074,379611858025047785011482836,2317670402008590994683928187095,35421892403824187412698,295012731564574974149791964,2416686261896018120986900336861,2505885644570463920013420826846,2525699939344351588941450088672,25962752021863400147132925538177249,218841106616742743149580516,2476109802223759511185823535335,27451673835331179581674,295005647204103767823323373,25962752021863695240977312612389102,23909610725211147210993,2416152819,4026765557,6174249206,10469216503,36780085497,38390698235,40538181885,44833149183,3490025729,7248122115,11543089413,37853958407,38390829321,41612054795,45907022093,129756063437070,129756062912783,402469848453392,411265941475601,398071264547090,398071264022803,411266478346516,402469311058197,402469310533910,411265404080407,411265403556120,31289353326164871090457,33650536567599693697306,394124871286943072905269531,33945864629959086248220,472847183614237,481643276636446,468448598135071,481643813507360,472846644646177,481642737668386,226526510551331,508035851194660,516831944216869,503637265715494,508035312226599,516831405248808,25962752060549764190503219527389482,2525699939344351588937154597164,25962752060549764262585005237047598,2337514919485463383937099796785,2476167837747515523381427867954,110874169651,86178107700,26714110299565811962166,3109852885197285618142229631287,379620269776376397173166392,257527913381994995692802362,2079954478262363281442927644987,276870726549865660946780477,111947911487,110876397888,3783414369405650210799482769729,461828554846805744978694467,473913975381508598435877188,2060145022143449308805405741381,2476177510334592010144664064326,116243075399,301056917940763964056211785,291385511383846930658562379,36750364204313750999373,228513546299462681098326351,2387033736919700929549111398738,278084965896596592349352276,33650536567599694778709,291386101679666085457367383,2436495720376259463441191375192,297423793991242605182685529,308311653576219430940381531,28042366043830084112733,229723062631056051436032350,102284431714,3773395991840173693419877044579,696981374102783336584288512231770890441060,696979375635865440794415236090395668844903,478750269027835068952154472,484784271504135513069195626,102285480300,295004909280271238586569071,308304126367774272855937392,2525627403204806843238224007537,27747218134252147839347,8600633083084024076584563507335544,2466236504464184582819367489914,24501764877506079494713451443851643,470277161668759962972721533,67797605706495997883648211980384342401,301055294375075096216506756,111948763528,301056475002715806500065675,111950074252,37634727005355653271949,301050276302176920407773582,114095001999,102820712849,284125610047548079492993427,295012731672674566863458708,1881880445346907620353327534485,2079960525695456527984223687062,302259054529800367040696729,297430878405763610013012378,2466237713242430244858865783195,2436495720376259463441191571868,2466273982050450724810612576669,36749283289814641971616,308303240906033336071000481,37634654943360616010147,696981374102783336584288512231770889916837,302266581756288516842918310,37488324078818037895595,304685908918637764114682285,33650104160455031427503,2357267558304590876233798455728,308312391481982579375968689,301058836456188620449812915,250274653576205597506572726,3773395991840173693417729036731,70456386216624323759461067773664432575,3729382946277003715,115170382276,2436495720376259463445487063493,461828554846790351815905735,479948568225676996370371017,250273620792726850219020747,30551104963943676744141,479958604479581744309408207,70457359891139638563532955323616924114,110873776595,115168022996,2832560357779561272978568679896,308312981777792938081489369,302259497341767518455140826,24502240263406274219370601326875099,295005647204108173386584540,37635771961429442105822,2436488466673677722497690833375,195868859424670205243167200,303466651661380148934578657,116242878946,2179035628556287330485604749806,1862074615562820714623477649903,3773347633478683026015574561266,2416716485631858351272060948980,2436495720376259463445486866933,25962752021863695313052498836361718,25962752060549764298615998862889464,2436488466673677724694029636089,102821302778,36749283285420354081279]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 30977106581936343067055640127022581976775783021656132571359907112687265080303464282296427337292472860907015747394900615983431189810705440148119912307563612569259413141843709607079665095942104101829342395365260193343225423029036949378162185226146481088374039046635146548994583434578943036565341435335727277031410549543028605554302725350402530222648415230758401003086229126274827402556290469296438605957876516311095740694799588667924139270826881867543775835490239706856412048362848559540297091914522113315397902853200280778635392459206557489877519599796046283551168627722571094034841680706823221076342432210407235748059931390574405176795071805995228744853331746418610276386460383869243416793766026544720270461836524771190288067998939283569107369266752392090470393585605606331691457603862199770334815937927102521097984867319275686506468925466043644490786057765212553304359564980121122535008076993295169607816454956859588133334660131226514284542555440603435640217655306485192875546802072148917725273721055193947994685912385239136249857362587223333284236277912885694648406636741841617723114577733868275522344991087799014934600303589910870172719970067142311797699466013275711399890026478238452741894871586581262375874300243596268758662822041298152533476160836613859901486706873723826673094826530300998412856007406465028652187284645546126369410848676266621056247539988344953230789085924906624136614005054765827806918125604863299978513102892494397789645530768453572706082555812226993001388689870223349833647951851357347120105278781894239327523679926615401825294816505752400306869469685118108035298612351183958539499638164455616537040158774042071208555908356385449900001481247989777122729928545630530844651988990062850806689405124491235001784315138578912494287434000259516013064505085187956017287975932211687734134632291481184269599898913627375322724037121849031080946959607429205128159439451638655433372408339195136300137640794028861950793755064001711639077263211410781323874127075134464111005444721616360482838413236518836748176650595802838732093601751959250043627294518836609733786185632665776085829239506448216879544201809798273855500817022443525021142300445170061117820167826436610789454150987817718948026592275954736915771167224532005512337001080543683927330025763588177721473862328651489925300061483108099023094271355398023752057476027482469824356924495418526589507563470024414265628196288375259600484606366804770413842456939871571385241649912844574382748593541804813564728023996904236816318846625867154521716395434121322292083011992205151211056727872170360668269938124528858182246341460694986189206636213648791045110219300569277125022445019819622426592980375687031786497591640434069935816010963636813303809304730721776947558339181750836598670118662970506148169071457802003245218246533013749291998112196134851853121824368024466903729042792728843170833816612502931809987376473942880084598762278546645120906936802286595167540196662840865759651104085514062594912954598215165797644663155181476781225376548026701985644349285657122598924746495608215340429535967542867003812790420085949789509971280400905386135672349923882196461746465580985976495005260042784691455552806916066120936260615193509682437695881023336902691750298383712574215639910931678490913472776828115745426371747981765428701238881944409838103506062945158124154179178694075363679846845062992164712716444366743309538477518773921454545151608036682632989670746767017162554785954473566636303689818169386380095645015298853302251217904076492447713919287704612299548004055400965179260985687441081988159969250665496153601491679911414996418998343416049705256149014280861330450963363727908223617494675744250304452352511248343710632547050778320024488586010932261278234144171746070432805055781670655755818065682290138729341765177056198509194302864953528484620139093507195209581359514392364234366038823342034186277061790161695511992816547151432968245559293104637352256167882661676977304292726284056039810390622466249853202648042684892594534470631153553404048105433846810034574705977855091657497842998466153393298562576328886683856290247942366756867988897740932969649954189327819483154380335774181740132872308635883166815648548627876609017047896824441647773905246109363182500200923395803905480391514881630604202501270393045698675248880081174530)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [301058541308290038167605768,31289353326164871647753,3763492480381300654491941311002,229723062631082441593033243,113021063708,86177518109,36749337333016075899443,257527913670278155382723128,257527470516024240295744099,2079965361398698948907810525863,33650104151658132509517,2476177510334501825987165655886,305885979580639835958940495,305885979562621034839184208,114094019409,305894981663805400258057042,113020539731,110873252692,25962752060549764298607203038303061,295005647186089369313842006,20528274693986792055417305246896983,302259497341767517918794584,2476107384224474260752938898265,302259202175810550217937755,28558900526089675536221329599468380,2416716485041508486718147040093,1822468994867658184605565195102,2436488466673677744486849549151,11463802741637730780768854765273774480461960037,2416686261748444168401519416167,305895129976429694563029866,3464757989264803248125348478813659630142671687730334083893625726735213,34831632655246777521007,111949288304,2466271563903663596975080739697,3624823851101936661010415194994,297428516934256594264888180,696981374102783355927101626065837685216118,2347400303698572666690706477944,70456386216624325530816945786311742332,32470161148251430589310,25962752021863695096846731642180479,379620269776376397172642688,3783299521304906568672933286787,85080896283817780883480220993607144324,304674690433802035743036293,116241961890,6302337110022217366123336329868592124012564276908832101324,2436495720376259463439580763085,19959772940113096557003625862894543,23909826915584906826705,297423793991242611088888786,37487134778853996598230,33649779844097590301656,35420667275173707650010,36601258895891119215580,20284846164662158320711406885868511,23909718829193849738209,2476109802223759500190170059746,2505820363166608626787749041123,305885979580635431469421542,696981373615926245292694270235690526577639,34684040540910610682857,33059484033738884518891,257528946796050265823351792,23909772878986988360689,32321614270791040504819,2416686261896018120985289528308,37191554706249824998390,34240472037204135482360,102822351866,3793203037191682791817545257979,3773395996563116707419159270396,32026394321216353145854,165508845783011474051887919428822176767]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 121877638309252956874186704162156709360979441078786024641749956733910552593375665244658906481569346942263007791888711189435926017872690367665435431000386482789520107657712007252901724327181479382306787921881677640205822146549332688819448469384445339006170112014902531755077720358497373573896288387646278093009894794015286199390263168571096423258576430714778802707516117966626480287459863756941968304643907533206994660234992638402794789284158973813441417053559088434472370842362417670568962033591252583772873310772545144093463993850146830745876479417774973324612018163660332062669806545286194500971662124354648788865763702257939886573744115919744647582543072636952476887921420192449338141546519200337332003554379630048028498118047800690151466458633438503770207484531224218840664889341573101278117174519998399127167747199420253255918641806051122568961356824493904815835960053371818212983694835247952701215223513271528275582581321917127321246560080105145376069928700018895155146186276543271865725349112800421209949224803473345560093805817118740153212643964308020099614566740547323804177553726949675313874482130982036125251610893453177701141868540139961633661452232140598485750492475594591673395657714754243303377246950593664185294603558862081000473878153900263717320128135920146537563101711524354439105753792630186162062544162848370887734618214825513044149213572504320549380673503898148539587684486406881563024117984144568732038856727881185800190673522937626113774747767462360128698918378556237329395289754150090235879791719108169149405482524728581326584136797631360982868715076367312153979318215028987130163161535533428582109732936887834503736758809026274583923928430261569714460939967133084193737927731330126330638768238122039226202490091499619482797963620163920107879852006634210673508498791641165641243833522291920178527262299697885340126782578245250990091650926037166620527907447196699569968044490015250462565044146622196615152282834206297575365354819650139772305341967737931538133239042992607265998841601266480554812143088004363269428682239280030389482363548933570759944745117976903496870006488512046333125692085517852357913430887446366261157920230405212774786456072312165522170183264913729649321756550979225195852027710401144937582162314235761379325925465097716584460697075956938604010460550826646985497319065621730823477696925594329151316601635291407402350644283633042908987298692369685953834463339465989260835197584413399443931708510033076799366480438181315121934748570182132771847829673157490237929947640763349651171211118673073868094341345713552265162548476090997516941890031528309079253201758465872217836097100217403346615413845214680639164834695004615260776758331473741100997910837397166802200199817661746508062984757265413201871219047678975713657178337614987746285881915977389957570517110414631760276104958012576538660647132647992862930374279865402584707291103430700227547048547593516708340715772494502420636216006735680575275718305692551214519949207252370609680301360697161122792536729528920342911725048558173321768080641145759553021440045151768101786900422466695939491390)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [37486702611429177889793,459410703171527897864082435,295010370147117757173961732,1792733046039803231030173504518,5709671416650001142840272022768066078206071817,51628990822562457322556140314545907648786451823175758005965834,6302382007354300410757918783135533259989573647379239048204,6302382007354300432535990266075594921645548523012404581389,51629113452142761515822965254600517130499353839396492804396046,51629113452142761337384309309227041569214269032589314214892559,51629113449147779107083956504098140425770426054559394451198992,51628770170146625147979684234364058756513295456996025324311569,6302367049981213082231874946672681907175521299288099689490,6302310171625420832580859412754452748686580117389255676947,6302340103178730383810010948491024614557987484013797086228,6302292212328104383297913312957074606199048748354755662869,51628794672114519737969231717927599844403350949746895746274326,51628990831543750571743101586347075083978854148354535247352855,6302382007354300432556595328251221482842599927171878523928,6302292207212224155550943970247614697092150716342230881305,51628524925956544166549773649810933149633946304479225173021722,51628794672112692414738874760078626435359146011069516715693085,51628990822562457322719493130956421868813646111017946412520479,3763492480381408751883483223073,32174472690159508329506,34535655966782998516771,33945143970446965806116,34535439789602838221861,27451890065298370401318,34535655962384952005671,29517817271173190390824,31583672463447323907113,29517817253581004346410,31436639013189729227819,302259202175839138057458732,360275537912893099765470253,340930363327552033328272430,442483380261475680100226095,336094070185619924984599600,324003336069812544786797617,305885389230775280165753908,257528946796054668970464309,295005647186089374683272246,253902021276796855387788343,297422908529495076428682296,308303240906033340366492729,297423793973223807016080443,493256788495342665231176764,493257378863210619048629309,4278463445251997265129083442238,115168220223,4129915473879630650048376542273,4129915477421837873158001595459,105504937028,105507099717,475123491568991181428036679,484794307758040261008233545,489630601404366731524510795,109799380044,109799248973,109798921294,6302322144247012275077225065473770234479177087496913982543,6302322144247012275077225065394542071964912749903370032208,6302322144247012275077225065255892787564950159114668119121,6302322144247012275077225552271407762747833346629330834514,6302322144247012275077225065127137345136503717003354543187,6302322144247012275077225065335120950079214496708212069460,6302322144247012275077225065354927990707780581106598057045,6302322144247012275077226201308515079601286912941371987030,6302322144247012275077225065127137345136503717003354412119,6302322144247012275077225065275699828193516243513054106712,51628623005671524914358903068262735829886970183432916639716442,51628623005671524557448978570099535287835221902918789880910940,6302322144247012275077226931475260811061422175042418283613,6302340106833153575719132808976268415438594162835447911518,6302364052075979605232544658148567639019588205634232030303,30255578934535570723938,34682797512225863111779,769322778040908842712540465535484352688642926465815654,769322778040821729760940022096989905475191606596637801,769322778040908842046871782343636529374694139258770540,32470161148247404024942,37339633152164432024688,422944893955448308706315736271528060395994446141741706602226160756,2416677798529620899475105158262,51628377683649538140399232779178120354328954605738049014109308,166173459780896683451945461498086233213,291385954105665107338073214,6302310171625420832580860224278617861981907045860745974914,295012731618624756815860867,51628377770454331763440213428697328229890851485236999069406342,3819512132756706440,25962752096817538851023880478266505,4576066273292424331,51628623005666408543476634155496827746358919380730764185605260,20447046011897116604632826269275278,308312981777792936201655439,5709671416650001251793502589716905819424724112,28383135660396857166498342034189268738851882949719656021231404993751815313,270825064199759061132022931,51628794684087141151005766495335254801440883101192517812786325,34683139858365310702743,302267467019816075650634905,3464741532812815929417000895564626524111455027606696328384216904799391,2476164203885642158507327034528,2179039251643550627919248626849,6302292197711036058298409097621950501942455623074197050533,308312391481982578569745574,2337456890013122228009368130729,2436525944407211570107343934634,264782796933714012697236652,2060145019929785945975989376173,2436488466673677744489534297262,2456291877425353621063954338991,270826835087190140470203570,696981374102783355927101626065837685740723,308312391481967185406956724,5709671416650001142840272022768066078205318326,2436545287220307378776486646969,279289906678997778231399611,6302292212328238187769104496695923820508684638523791545532,6302292199173028410039623763144683233188064378374646437058,769322778040941523776658722430870045027466318034801861,163513705180270131314024230653755331782,17769470778161000238398614088029384,2079965362136568718453262357705,34535493832798366831818,36306615475246240863436,299847992103104139846980813,4090308651047897095818109195470,2337458098201018016701543388367,3109858921414632362678089487569,483583020178604684298753234,295010370147122172668810451,422945295689956376278911025786644070644188426376625380571856803029,287759176754973586400646358,287759176754980183470413015,4107742508908418264,6302292212328104214501243889035225743461565924960055366873,37045314008291889779932,295012731672674566862410973,19554580314809042693171859540841696,2337507670653596706381431477474,295010370201160965587342563,1388516896887678726222996641882120607732967,1350403942564537833399225782042702287705320,259945322155253498645157097,302259054529806964110562538,1361255759516408360197053730528824851633388,3464721783543761483077652886546074566401819387289990464045731032634605,422939670082563669459835947950327660541456165929901818302174631152,27452052210267646137586,2387033729982698209565729756403,769331183504126175763820202909767716260071667911660789,27451889966313866499319,34831632655242214118649,25962752096817538851017280992875771,2436495720228595419067758449916,29518339723916216669437,302259054529800367040795906,2218613433034261641730739705091,286547741313379242513241355,232516635262134434264504873020926210431047248873709448058592398729364970444045,34978918342278345528591,2476109802076023400422259463442,3109856503562993133419739550995,308303683537808117436683540,28042438110221288936726,27156489905753658496281,1361287663909043520254777381361671472125211,2337443590648406740186889229596,227305653569584767202825502,28383351367950401470994473988853730721633619476504417672302482059559212322,168822178809387606603971444087015478564,1862070986719092325309359887654,31879811277092125316392,6302292212327925808539655644089707538972516906864779498793,28383162633512784452453941295422393254533807358599624147350077600618026282,37192905966481298560300,2357323175976059072650696004912,264782796933714014039348530,19959772940112653781115855713047859,736385646435851453441022134830014390995975022057887034,259947093583189105867265340,3836152894397205858900489783390719197829010749,123626479682905264308842688850356737343,2991065034675804242282220557632,28383108700452198712996662964449878884842802922432903816609763916552377667,301058541308287839143499077,301050571432054504695731528,6302382007354300448890148940456267729084581083896752674121,3464771149885929872699459274693428242104608955669500889938167831237964,34093618750726335108430,6302292197711392870221585587592215073434817996858292737360,20852842772501821809555395412170065,2436487257009826217531498337619,102820189524,4143813095423579477,25962752060549764298589608973473110,6302292212328104366964359700752028359957067591629881513303,168167626213903181131345639724951934298,3773395991840137655824617051483,37634727000958949561693,3423140386208716127,3464762926983458044621897654085463684413816911379905292926539458188645,51628990855490454899409945901114451068035151425416989964014951,15416493386690639870343116580033899,94767125868,17525824341162468728607610947966319,261155133526676654541411697,222466703393909317098968435,304676020545159103629890933,23204334450932379557535878146889079,74445774203715787254945616538280203640,27599482034482358162809,696982703330798934589699265315005591983482,257528946742000473762338172,6302373027887393074370862584883031738039299462092507354494,3464721780731227598746253470123618532934845741452320319834369610257791,3464721777517326978325170551749088294821513960451107855163244634477952,3464721777517326978325170551721865705467838883374037886568703177561473,218839483177187659347858819,6302373027886634827249394920777233282597535506866736764292,34535439789602838320517,295009779797257610433041799,85080895838114635599865756829499790729,301058836456188616423282058,2337456890013122232409830593932,270826097397773511752160654,3109856504005751019983640270225,36749337333015270102423,422939670180643387363765323350984701036529814009474206911463462399]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 20431603742882225484994832734710703443269933073831399127423448762621157616482031300830404095513962979807079944805914298640842429988975922015405122037025622100971614895116503334513820019391663633515597611955407558969404103048320211871179250121520292628900072194551597700920552108299442509260816552473248147886081021043794582860398111806397138039975281289688026322461062550731996738417643381430097677571832525642965005115952381159367576515425653134383773042420945942350825268438275509119939999012362848918384036505611289812761604136558819978325651703002833989757847124563780387123249300189428904683061949397572714851581755242221700600804026446550324693193375647573328015230922952415386371935596288239313806762183244287909761948476090839202153961362614980465286220764952122488706619374631275992597879762904729511347370061520344583232602139896618428986177709479787901928052582431185973233547657647450361937194716438443419525637806672272823023477822749913605179557402893963972875592163107711817212519857927096186043226901569959669734152284933189214354001966481709338963732926436635800031241215104128597855116516833511679928325190595067624881211958318350837770284285609110101821208317616765038349731418491940823192796700003748691169929438519987828886619052014830238740594262821321075570429280433317592415208452526628641459486822837273976286917110895533112101466238721839015623558706305482093276211110049437585415519013838240985073398855121742066497927290486977275590958042461194161845005930454677615385901283262142922229646971358435507685108501585534171337973945179783594253307813201795096465493686416597719502967230818878588147600004232872187431242546049283378349489207921469172794311356345117757332315536768572145917817483502896142901144892289751541486279391439607856319240444154159028484850928412664027594229566909606736922627754540215905704107685453181922022470061784916229866660392015694132598942907462598257404214407442947244855985021949366917468599484063648421109032881971476012977620697395553075363877610866100082381887528019254798157395447450027360437460417291554807435547515639170012197089793682876514879148121059290225568843440736121004169502433876722536755105812652343613716762332657360535763119560439691133766570870319353435500899145861971612436310046339970282691537975312549906644237874279641985351291376989775369656099627330538726420741255111091249456841908689197872908683335277018797910580621437916842431449157254837806820149721114925335653526537715450544654268174222423392808864091721082054063623785712316581185792447958114823474921452045856938559628405686969622981656671339749139484165306241002055100980059002173462072478113028096043175948605776732060070379792532215138984162891609336897781457636388614178968869105835960271173727835503145456484158417841303298932360709701537329840176743012917147046875989139796462730340690990959667576671289847233400900660225030996887995509859379360422478409780679965529973142153896724945949648106219866171755064342284531541146850786019506642212781046239163849915279635462599731184828790927834377026451117663449600315027430789159256500426030552882182779440966375008632338318923691778806762081245234203417850610730812391625879919523580750263178729364428601784014014502925487473976027107237770877103975425125690602933576192006759213529160702191426919029380029403914699988747028323191981263397552392826651661509313210181556664268244801772308875945308988594534427236715962523049423083399821106044868904206506958213107737816940037388684452672376086477347312895614388287950161531510581242009995847317797941780295334101207460014840232303450707849883856909556167348533146786430273507870453451986874876179833539304170346906488041516380102668642901935521197554046335432501459398719639883777407207073397437451465287239374215931724919286660812564888832067825162215375814)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [6302382007354300410757918701986087804754325867191847917064,305894981537693609132594762,769322778040892508494151924091788446627853499897255573,51628377683645153412468899049538185982394122569544740851979927,217632326569434120623265432,1285031179043337982554932309686547303929499,305885979526585640750290588,2387032521352044518912463148702,2387032521352242679496432883359,28383337896205996949264693000270385595299879613493604051171927578719327905,11151712112846314364934975364545932863846323878,36306507388855183972012,2476167837747515523384649160365,297428369414349415783274159,297423794045288006176937648,2466271568626570575564973414065,34979170576848733148853,4090308651047897043032960767671,51628990831541923248512744628498101674934649209677156216772281,422944692671279151562116389813937537348533907193179460844639262397,2436525943521749829172438275774,302267762492004611255801535,2079970197102013431823213237953,285334093019179959473772226,6302322144247146128549078951829248764097001535386076616390,422944693088177806535921827795314732549038925676452793735582095047,2337443590648406740186889230024,295005647204103770776639177,2387036154918913922263687665357,74445774203715786664649797383481398991,36749301299813494134481,284125314881608709078587090,28383000850790494192046614100474517693315289160994062849580126508244309715,24014927624686742370886763183380181,2337449635720280714297320445656,257528356446190115056555737,33797732162838648166110,357850307612056555664676576,264782501767774641478080226,19797969284462789789188843412526819,25962752021863400147132925269546724,24015373314535170207209913720805095,297422908529501671079778024,217629079942488143663765235,2476109802076023411421133739764,1904773562742534361960404619185002675192710844151624286706313280041345568291985145,6302292197711437526160485318772496994709870371380256872189,295005647150023189973276415,37634727000954654070532,20284826335851861729320266833139461,37634654943364911503110,299840317068524611945895687,307093871986212386994329353,37191897052389272590091,247857539806734889492551437,2386996253282290156061313079055,19797959322906951497886674156918544,5709682301696517132684382637595283649372755736,37192960029470452225818,6302340108660030431802702421000669171234347826496457185054,11062509097488693951017125307846814380531062560,33945143977044304172833,304682366351142062699190051,34535439789602838386468,3464721781534573988304481180210760788436364788942281607918245417096997,51628377803391831107976505194968405023503543072428746985477926,307104351286022945397315370,3297028587833333547,3549205980934084396,769322778219363818918515912609402033189809934956795693,93911471928825203202545370357555267075936903010094,4594082886394812207,769322778040936069954192185280888863518815374061901619,3927605124642084660,37635645810052944598837,51628794684085314006159595712704090251885285666469936786347830,51629137975063108998620910918956653990001575001571084035462968,35126834603619243169593,6302292211596952074995638031090084552423726258925088315194,37340461887071689807675,51628794678100830444329608089840608775423217148341855106406206,27894846077230726387519,35569556421802632582976,51628377683645153412419895065631581381365714366556915528668993,27156868263103848159042,37634745028553745962819,422944090486426177749676327959578647092454693897235012393855391556,442483380261466868974720837,295004614078322860752017222,279289021235282238562309960,264782796915679820830971721,243019918301084286475343695,2436495720228649453464509323088,2387033729835088219379450681169,2169124850849731419436969727826,1881896165367509749794790807379,422939670082563675306466961696972007361966711053702904947523491668,2990941722028486155076035450710,10304553583165017636569135665092439,8600633083084024112648552952436568,28383230043253885719249463639002606439803875945776704043381340414793783129,20608176124192823071773857920718682,3464734948785668788207600459527573106059912449191154916245151319103323,15091123008167146522075523541243740,9087618921352024811390322480584541,3464721783945103687264233798172868142470546044696719220400259891238750,19960169089388443691848181800867679,166172810535768285987940306368754325344,169496691514600756586147933799960254305,3464762926782688883773935494652766082822137523434222377569503818323810,232516304045706362971893275492185836265404926501694780207018980476176376829795,37045548195469024040805,20203577843105996864890802501654376,226095842306254599969642345,3179184782133857213492353767276,1743228743095197694121862141806,304676758396687728357283695,461847149182795861154797425,51628500415009914044648501006961000108051353687496821291915122,29517817299764519409523,6302379024064127756097555272471902655538257511370940782453,305894243703966059134752630,305894244640800547561445240,19797890041790804217986280237176699,17850550900179861893186884204631935,34536502762275232356224,1350389322679107626046644106750268573063048,2505892903733876423708277282697,3464741532812815929417000895564628518683615450711965819356908371613579,296213834703536110908839821,422941679662461123328481553427544268383302364962760848238785632143,6302382012834975983451173157052192812501087401394329393042,253901135869125508853241749,308311653576219420471170967,1399410589795486789484453142734697555498906,1842265156787323341012868405148,422942884865952411569053384812704595601703764338468470082403342240,2505855422014873001692840204193,6302379017852745889998022808574898308054020315507340908451,4169488446050004713983294314404,276871169560024181851690917,305892916078840100493891495,305885389230764286928852905,301050276284162520556804010,3464762924773967288592891012217606225002268701894517722798873774430123,295005647258153567937763244,422939670744652636986487177231421403598012209546217056509218822063,17201464286141474253042658635290544,302259054493771569484634033,37634727007558166058930,25962752096817538851017276697384883,270826097595949486737201077,2386996251363792715008245798838,2387033729982698209564119111607,51629088923229160256820400515333610120378283238689571020773305,422941679662419219153714532973213516450744931426615382909268563899,51628377683648442014171240584894771327796273212829004681484220,51628377683648442014171240584651382412552453167741637666052029,32322569069099636365246,2387033729982662174168150742976,232516414406248043747711124156033567814629092445416948712143117101607375116229,25680461966938727552967,6302379020410373570213495472700099470445092548601326114788,20528135976995314944658188500899816,232516745622653070141814436838321350758196335811248098680922501037533424818175]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 127180732202457346858546959681298688998998278452489223477824739256298179064478214036915796686297749163840763210044575999589624095513686529858345703333676082714480568501427339358304097204859847086451023302053571622372572260423694620042599937121861312681344899268139377297825689179993478798048380036859311574374987867383744967243161063758219172595533950988885719044071265906518002520727423705177127426958343335875703899720205394390716638668660378114050966141111030671673755629010985183697826718064465503584703264369615187746207086929827061947607835087639737144511719089913299109938438307572799097630475168126205601705871828553936171860801360929412074661517908998544772894917647740345707970675292735463008459753907880708285438147348550502549907886756473108967241026807526861795782748735606706357003000398989648333482585298521445088997716356577161335564601717195206057797200026087328952252127290260730758149460735685458135364772637796505505813298354270348352753174195316061690913345494506409099912961984200805139874060818400295802033371308981963733947653693546253045684107479385162535117192604756749120261754824892559616157770810697387977622358011214849592617139628393192350295612304443589117558623271468192513335782434205266307808512730423344020077529090165852764134376983924747353185329981038477809939227787698976688134017984534378083732481289842756299702979277805298229263765907368086506858987854113761008253758255914779014551529996472989377094303632876957181495971140187363697962354261406891079416022113251592127313968518728490192953128091970473663589218687693531525438465242750917198045748569993571092434329569183015904468744543500591439574237572339840253801330832422382790322609011966022565221049029017065008573925150987229771725387161937507206501971002637882455353063493360407136248918318965510897380810997266908699460762414167124183347674713982621088083496019347000325461886119204547174145540875918501572818367550279979410563264577450352663185002029705820793680398956130565578390538514359720264927568538523840372175798993985678632237931391105885157625219921281701448452153696374528431738773717999065939694159004018859522559172345174588513769040417318230316389963252184443535440114089577802895333221068580313709451628318855063830845462009316237550808490019919685182714758760559279698520626651437501234117557443433069882622137474114161148872398281287917668819736274590929231095337477431340394221716425786981503257305634377181842864824173163356556944016729219629422720741270187368254501967370692798820194992719698568161238924956500088835217042134283306338284323697955373750334211136545454550212545332642156662457517750713218883821205363246680406197731536726584073131424519158919018092702631240975516954569702668049629717827000061953112516605128192269999809011390409315949702196157138906368291889463427629419595033657330550585099680272472228095661970039345659227678612155875323134779263465920545223768396189538451816630335931444790327540091669243253361575781854668939004227258221265242390485190245306640881733168058613823956221091604790060916011442936824274441627140557522936851322439290492460987483411338528044344829830523858849923232401654152082445180660025820379026552588410127221112629577107159497456518575041070984469462132158862199730084605134461771949146827823275623831141359286131433490713233015167340338147926462873486546572885602267009480109600800776306283766782037784417173261042790441337826522034655970292249018600155389317998124192643008208241703835441473936005767270125920436715088218035217582671563153735016847598156627431414579236)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [51628377695625448333538627492193633772029724429156214746945638,253902021745186611139287144,5709682301696517132684382194459028742048716938,270825949751560991858006167,23319422911065019685017,163512407106055497606972960848680130714,3464721781534573988304481314015231979620103638156591243808414452979867,696967412583903371714232239643079863736491,308312981777786339131889836,2416716485041508486718147172525,297422760703314519340652719,1822452069906255648387078723761,3464762926782664366838438019524448498937751586441927023697927546902707,3793203037191682791815397775540,279289021235262444668557494,305885241656822690489342135,299847992103141523242326200,51629137924162293475583728253020878224357631961676034669320384,301050276284162521898817731,301050276356224514788038856,6302292212328104214500579112778056456311750629851904907498,296214573077765996479420653,1388518230497150359338124037827282993125614,2525699947904559663630645041391,227305210955813391914637552,28383337859994048654758260920118639076414861681208900375843464887535966454,3763492480380958365525756188979,257528946850100063522167093,295005499630151179220687159,6302379022968001462765163634790970441090517944008686475577,2525699946428766116524559079739,232516414406248045555565481774598941095930201950996785946742778067986458908988,232513542619161859924055830782486391603313494389052405503342273302960674052416,461828554846766162560096578,2337458099824367543776212195651,302259202175839142352951620,2693850619857224027070871640390,224886916450593578097121608,25962752060549764298607201159256393,422939669984477972553109665239406854624061306780850522041062037837,307093872184388361979369807,299836036667092439093516664,217627899927345770741668217,6302379024064127641756033847057654352479870378995420010874,301050571432061099081243003,301049538324314381729175932,3109815400085126236027799542141,3464762924773918233766152738810875221134911709832676549024351815768447,3783299521305122741461758974337,2466271568626570575566047320450,19148912316906225125729595191335301,295010370147117773816502663,232513542888776141360034024740190596095847448595248393782343186225032312527242,6302379022968447651918963552431246560033797691871486843276,310731275093820530595862929,1109328481019049873395005069714,28042221911050895464852,2436495720228649482054496197015,284124281611710407660214681,11062498205793928542308084703341014574829967772,1399409258295217311876067279793309754202529,640152901175659741622758169522959585121141412969711128918890781090,659898955863514214128617799713647791180934243357314087279074089379,671417487764762656423702583991552571407363273876968036402459875748,651671433076908183917842953800864365347570443489365078042276567461,666480974092799038297237676443880519892415066280067296812414048678,646734919404944565791378046253192313832622235892464338452230740391,653316937634229389959997922983418389161003299894779767825679653288,232513542619161859924055830789794435040527192748147953045405352398458254924201,3464721778320697842896816593283743051316066216856371322382023809866154,232513542619161859924055830789794970323752819126825477197871043067499291810219,2773165830933891100104580143532,422945496434573339381789969661684238327078637515498729382580885935,2337449635572706761707644033456,165508845783010271029999256279255357874,11107110622448441762810362592906628391737498035,1904750941136173956499271632796118464715262310576625139237033313063497908617419189,232516745690072691502578142991812509341040078238367193997041610298593943788030,2436487257009934314915255261695]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1979524573976952724875128816501302506009424628506483243456748604625629155002567990718706888886235805635478383781806181597344436768598665293831234722403855526612289717124555695310703905204004475141648820686561184888980986976301777779891332991085494761684485568059123170439818007175248649945111930163356350468675197941951793503979495953040750337155019814268542316740821941904055210389461424734236642788957857829917110473098711718216317761175104572361534281497944556371186729130655847503310528563409238071919885201394396829964516664513022534285293399853793556288397179594223925458709214221373620797001588808137620719251975461970064387595219219706633244750797917671819377306099844321195465881152531137484911707505888021293874148740078793316421567211189055053814726959209993437504683778254737246308104233224048082568229276191223905294984739409225459431436210242565073068358025870988557291583075467891617218983574494022885505852311569941164995995296155714641417036594620370873072075090506647331059432787137562785562655738085158725282977486607646192097439792038726128462846932430872352945774594629449164166858856697767683676460359386987166938912140544941734635062912210227723211512716668494490778234564459390599463216082027339646718993065185159453438368706507663933107151966006341364919231354271496290033893164789497233077772407323811158536269315825704056511049867517819972128216193760384514486996142404003298461738823749930496338633493491790509427391822008651582050160877190287465752848001062660853075928264442971832494651378003934499979236776665713058127043568057139141234531515990480518779689738329626631458584077091906413725844809230495299405473789841301767109518161134675723864310121519911179897149097436379339682932903931382094638811669776992762275845345657914578866613833396778471167661385047227084116076197334304304247300994827794147159869246412300400621252046189249356473619635069699250486597914760800087176929159270460012327494470025208678142134207070261781927705434383762534256383000638425304932083144360165005817645306171103848884011644729584060073054663759423438204155491926982747411370752296680258212695663753123630561431766815986407334364505614544427673793550111162772396676389886308822280264254735606232286395251918245931399410114279753506284125443775410889291827429913878403658711978803432246438319111576664305168496568781736766773570180795543888384931846337938594619961005481579381151245660092955531423462902086623402651196663874585783617238024398883620689322927738193482321011182936007544232946425313680760633257477038210911932054382816129245853618266543756974827368468749215620220131338875288947847877494971179161730950064084461853485304461776202331238418955308688515209999786845155122371491071148928725751874738200790021958965485702988241972020142718373324471106278349464498599456506662501008711028179270626218767097064278129215142482934620974420008552344231573573816296972863987454429579256347226001100622278438683937602272402106257418342939044796880536491788429794791883156862835033219304227374777984330793760706449549832472857623794785221322371203238452169223132167096542566112040911369102887016325480803042061493524023897298320946830656178)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [56377825827973983312454,290168910709783553533024876,3464738239794023246972496418187534930027639649549886806893692581321325,299840317266700586930936431,295005647258153567938288240,27009276309283224033918,308312980876996044913449599,28558900526089675608296524681812609,2109703727635435256167126375043,297423351251339651318585989,164842446616102005132628977885848902280,6302379018583496550772456178620570506619707368572867353226,2139382853850607218198875576971,2416686261453242209030447602316,229719372759770959008471694,85080896283817785163665322033730820753,31732093114755835894420,1822468994720084232015351913110,51628377683651730883536970345372413598621272707706485302663832,162184315222353895374032518914072779417,3464762922362530247497892248127507745636166646569079727949688687860395,422945898291728959710792548002643358461328736897058051661103405740,15603719709787537051638742206751145089471348251494207150098241900942129772681972882093,308310915688428876219194030,28383162636802587971136535754219142217116940991548373537124107570476522164,222469064811362123680357048,422943688334914677957349176587121426259166239147408013583101237950,301049538378353181895596737,696981374102595161235836397127579852610242,229721881895335532666100420,2337507670653596706383847398085,37635645818847963880134,3464721782539032886563168615582483849773858588314007252192548965620423,20284291498607521620078488072297161,3297028567968914124,232516304045706361363827167835890271593807295457683367799979856363001115613908,164843419864744179853863984487920573141,232515751771195593773856349630761079033070100921382546702757949999969935334109,653316937634229389959997922983418389230337614977237700712822086367,167502930630754755721655959489313643234,28383337896201978574176347684137268943379896860108832729203969157607234277,169496691425440050681456776372687248119,1604554069186609381551642024696,14037061710357084184897353447414523,3464721777316361637090774517656810309035825475358071419865625621994238,20447135079507024322442846011005697,18499667235662476670417514005666562,221260138991747494505650947,1904773561638052736994053217180790175469656430020415306201752362093367175706614541,217627899116645054008302353,3464741532411204035958109586440520929407765633005321815594731866200850,36749301304219057396499,15416453767772203485967539201743639,1904761801283066279230560489976042806681474034125643294079089621427196291125123864,232514868185827823133544412083832617708118626332484453249460897846321397144345,232513542592201914262222406500089070121892343651693857609852509670558965996314,1904750943786538957920055798373414580337208871993706494357942047224569503826615067,307089591692866605198646044,119644719020866241478286924346067393310,301049243086313020036258591,232513542551761998078317622832539021328994333011375961828703660580238240553768,301050276284162521898294057,28383000794839120834558087738221830883845701929785631353181903467199109935,297422908529473087269968688,123632889677110334247870438826091387698,31436548934595548846900,51628770161163503639045422479240692042677634668457985068800822,1904761800178274567162324287833442595466821590441906026940656004450088170437253944,28383337873164914624559887151088381117443002097488136187484647854439701312,1904773561196354450771585482009831312226313170082688775205001568545163244928801607,745385576194847825272360970181831409308952672137321288,127827189898759171689500842453987877085504686860542598297201354952700293425006915293059945,3464762924773795538330583741704549444308708139681383007999948068526962,6228816243121226863909629223116287410403103902066188360569,28383337879746933050004144935671402691422025941863992254545804741265628026,51026462663649090469147682595768626466022227363926384606124924,70273740852406826196531358279359785353045762852697733812591051625695548260851825874811014130429107104,270825949499359412725259169,252571494337902819915676777259990653859,127827189898759174339771439620560035182788703632695822608004177327923259122397534211054511,127827189965466274132255098967050047119286253418999835750217494455339005720259339385871280,92816594765805310556955144067758663352653658463154,307094610071945784263023541,422945295886142750119573634126926732429566315312468145975846378427,70273473821432771593521398110921687929274495429285058221551147708060933484403755451785632827751832509,769330818128624268952539220818507061909901446250535872,1904761801283066279230560489976042806770704244820847014007362774203756976595573698,316485244128768422346086751350798931436927011780608131179469685371040897807096275507388963466333331604933310038711295]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 6779178051543968948620130026381528014837712779657392563397336724215061731247734275193831787109287659283243065499277298445275146306963075176305171067580334596393834803765887077253372072890328688956300105737969885657876256926137843280248876734780125276587493975806687551100991617558150108168943653800879929023264448114487279080738585531278745840281914649351460711333399821882621440579037641615302317629848561126445729701605829970181803709106171552330628875837485399417056312935982272401517604560131754978842380311338931453886254682156325087239722310438537743270412813339668658225439248926463143095478242580019249493562203109310672457807414484525405771668879540336271532798597167267884894773286120982600819857146598159051857283449271557564487865852770657015461909794331513897786919903007673287439757918114847091446996356131695249212136665695833872669099433398446476580692523561835837788931356608494460766019351797603934559826393828142410862249436687681232460632717088654416491696145176785715006537834462698227136004275661058194189186235961535735491842041466036288004860595698561594829957279409373396347243955659054478643826618752068093689588289158621408222669644976247184801775169780445964208016602073251553431103743527025818043736457166679925515603954731624407484551093363794489585397782537870195501507143219299824500288265301718425155028522968161537197236958727331571573287591985267115031460913779316302013301944368435946495874752897556339093954086079204524658835559215494266235710060727434506431944909080002553309854240739333274443479163940047193850705147298128539526787432366486274571524305286402708300758402921502335728474080592532546692266780405446375013784934506231167311506650522112659753094320921233919266463146005022274056093964643306805084476342146436288275055219018308006833305845102562033565594013137203900561155751848152655136667055498076717124859281535036433192609986567306204536617225601555289091152709159874493523777526045287563670710110414680472835953752737468238347963641690255663522470449305563574861994558024282048281900677999746170920358042124850632843739826778146278970318175820959408138343227205997807419354670099999733057956043638185833258564639162511220838132918065037372445301128289215009713160949387268140099407022284955559740250059034181061021854839818612101006242275617418251459384156583134200046561987484379480568610655296567602833033504748974867141644624097018518509107891143320935399784763954237031273513864157484320654681788889870367416715920151550699725962383568407234166637481802678932575312553666472458847942165255165938001317914321919215333576023527596410207546841528823890237431069522645537094987506283374826345839534463360977966262020068352236537933506868972399134699465826299835898898947180940496724925405255805267007642487550431915766859014526738448389522670861270129380653561052200696167022705030248826424121476852681256073885208086452053443487926647929567973411699408628980012204735068783426291237431612076309424885650877387549985117889444387822345711575453894869682829389609341755335936273323999454020209084781168044955421167488167287926724018292171118222541499703200303195018691100338182824514404706459621194616994)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1904778083441201004006047227650491641094595938594136518423194033381465934234164251,4107749086650342429,760353544321477104085010647301873299338678844739853344,51628672045519331568547702146894403582425417629666823281876073,224886768011729934822808735,51628377683646249761715238248342467468149545833685835865955516,37487135018548069375166,3464762924773795538330583741753551434779294081257729280952637630749941,33650104057087244508413,264782354121753461305351424,760343313274623674438515747765334108562040943325879566,15603942063169925814227148028782805049070504115166559634671834672154571651369793625388,1904773560312310772142558312628976957064298682781500173790804312963753281882201395,32808070086888365074286096427588294673371555936714224181078244742775039440435000059292194862251634011675941303282018887540069,8578357872778009437285188928308271535063693515487123937981230583182247858908362009262034615836044,28383162620339306031254080911923402389072630100464736456622564411310382480,28383297439826932201447803552115589323111446531669444962305353367751531931,232516303978306495701292190027951835586830827784103781957741349224986893917609,232516303910886875545658481229081263896374034940361554576912132449167603965377,1742394607262568984937386479623791860784580,5709682307680071572554312752280462412087303621,57422600644052987413477863518919285422129979229673415679188033163393277584841049585443484376462265340444090244557,116986263029307291246060154489382936018,1047162825781149960357390266445892324708317475192996068781956027058040229870955763320455568877,8578357879244304350825187835994842564017434350507382196451414557232329654089948960523655797054975]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 12741729356827616551352987718255645270866640380750900464306987635688484539647395308830175920903286576848106582372660735832756689756577242784868141635512312977190223841663940842163506122136545703063571211929091554858315428377001769536314540679728421507305268195540042906575422675075069447611653906580413308944490863222216005850681324573016232170914365491293987082665356730736392527008115929462229621477064241758779756056571232826648605169682200346722974904149132310762729449269157047078827242467979051339306859513641468937895461723960241751743959224631987644036882412838547099279799484630359501184978280837760059197499706853504773181940256801330783641402645087553020008855103394497352516085448279048759576747714649855430731967744822240672293141161460113027805559276648868092513276674700795146313221913728828310070248106470237648096947968025815094623197250732023134215788748939857764144221104685079291241170751463968340250989558160103887291212923207587338701141231201928928807234478150883273456346414891681163222459527610486529602605247736579582583077946187124454304983305996907541376814473268955036694635392591569324099356082341491425790165454115207399067185638521205837937271650674908880308696769817678503074244156650466427941913709220915799216784227323155090685446148061719048620197302911399982493659663671873486848295684473124538034835064073353265834646901221378302253316925613897489146751354769545147190865699988698860090264158509967186821526513105610838632239972945574361909144992871893123547104201460052884685965538021703446609028056184028359069093888252660206699604418711892775102354994957299534626156245558151880687876983128041971576683383592111978309352701440757077559389562681605496972643765586218351859329682211172858010895827711815880958124866475743314587805452077234588114140509902920634504833342510543660532909432768523088738769059992195250028263756800517166357986956364812693063942891358305743582142411347375633540270438059723250052961205835819886867228633145641411891173042472595994532287182344092939308413209978330510239293490625422325009713733994984910158575648255502964499205146899886015283416636111875167986327947284638873190379201453792851508564221252340686473819896976813394197937639639930961343668006661962619504203939343835403409266251750589448123196066827793683828071747344287450598386622110639737894162510045455657251132710060399826349653817134749512139916478110071432524732935991789177346458537253663795560580196534757421165423233833341193175682499724699429851891312432572053556441930420384710410315977524530785863142177580881566253890072733777062813364906326403435171405290420321968038062157827526133347594431562122015691264665127827529704763698627250682696911560639746392572849114993394627963484119231665499891228423321978224996329323721380529671467538534616049916474439547301732141016288320460130970334396648)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [769330818128629730752158901645433227572856420459388566,301050128710209930880229015,28383337879746933050007138821775496824121449130305473216196355966706261801,257527470606111626542817066,1904778086202196169604110955409303517452497986672513585284721895406676423023140834,1904769038509499486362348850498955452843106387468477974649898201089976078618107888,696982703574168036743981425088602657791986,38633489352894897148486247682196926029877384001181910076352740335651662962637945710808606694242883419789149380607]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 9210731264116878917232324433338513082146116808515582084848888309406856346945340779940665078085057737593438568358374457421517002425721991616119974901032525504763393213192984621419701838959971726495450589260011567507265208107171120271030235835263040276199782659422834211351376485117184718141005849186993327498340949912809320307232478138526944817151519567484552931280663832740106343749889859997104312195109183640963608424584251468092204196919183708217309756008593297750815344341356418268353702082023454256223474255009909468906068270691829063281613172347022001283825124672220167381054548969177276575223250863696709296826219014313658962413918187522319869784672357398075984777530633989966234346875252299935927670408513837192492638129658714810359848989148277920043244675223942622874742468166066607061249585498365651750426619800667663300539288967396426801126743650239851928012793500247693679627664298909172650582339174430650548617298787525928902740593317458321728567782735595058467371033060529792732003794267700271351117598597078965819224890393748163223626426519758486371964284901446451672320321869663668303789562174965509018272223629300618032196611423359099720948489620973030690949278861047878493229275311352498731627056618156717303922249039288049787507484424030561986994613332016441732804555026626786367599759359736185613359751252890527110358876340319115693798547775453735898473346282987827827239055156409777353960070064236904688748220982400037693256305786580770075251943927380771780867268670340604928772291456926488458522494239321456626804177363031347491556061479377486551715457359599328314369565073047590661751102732896039387799571952183563994544400425708720559906343812311778071306154476342464797764312355394639344070438005652177174237795878909365275858835645798343447950314977538881732361542122941338851953229816035575016123445713633609082737709145830456714539373919727292915733716029353207746007892397490018255369732498557387280992096034043608725301529144618599770801996289902528719827989907927321286800053823928205576431801456115726393213852025254138423055567061573294040901660540557992428867995809212531338463638479003401276979525134524131670527921406165612385583086056973129872375852898283832613865343164101202168944042378529951561361267745651221968176040584820044522921785312109166476966638653948738071015992138824950636310534444122810251107347546720094288332873455114169152490945805025768754734122962211319809600925057667905357987403503564957615604782964063338697786662713092561318633593063067695670947998909347539668666715354110935283493867449701414218718674337121538221428194133278299258745855419297151970444254507784820612407324043191725792020677468447277143941045050695037658114686480170020566093370608415706572659533571653494540905084748392867209060553250146935284741449200096133880)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [31436548886215157981197,2337507670653596726175056699406,1862084288445315304944275398863,252573441568105699873661650736127025361,3464749760737459664117815499057414762330871847945751480385445026898130,15173054946590217608693901331046615,3464721778320697842896816593283745045158059894230180678092614230384856,20122368936631224314107737525559529,297423793973223808626893034,217627899350856430330880240,72450228210301701258760147431847207158,1350403942564537838235371818403174439133444,51628672045519331568547702146894403582425417539577237742690640,2466271567593498765285663088977,2436554964677522463775326413138,301053965632928879660015957,2337507665930563710560560652631,2387033736033464457321937740120,1862055270683437321935680577881,3464741530803236031963132651318113051104308372844869818104840082202971,6302379014198144210462203260330137651176497671867842470236,6302379020410373597436084826375176547515061143142783033693,6302379016025868685443376071764122049366212084174985404766,6302379018218121141439730449069649298440636613658884219231,422939670867228333916806082835008631059723105634393261098897645920,37339507038185021808993,37339507038180726317410,37339525052583531094371,31436620998791220076900,264782354121709476276445541,6302385000508047842006100845274251211559485148473391882598,51628377776446855100889548001882495539471831885191354028171623,301054999191141112865399144,285334092911086967051559273,1257880076069948437562737533290,3464749761139390334613254377519832905871019285500166506285669002027371,422941277927938084132310445089220560066733371342911622758769402220,422939670891733295331946340330513323319676246935856035890900279661,123631348164453181234062664049096270191,1881891329073755308344841183600,28383000808003156729010721531065233350013854295538623718669711096552759665,20203696703488673520364641367892338,257528356446190115056689523,7009594805182249440121809511586826833756100980184743124900882954515780955180792185723081588923616374565937524,37635591797640520966517,81853548186593037870064481060550849173017295069558,295005499630151183516180855,3763488853160777663870545043838,422944692671189345939810462476158673724388657641909702067387408773,1372184677047283867656652486919145144263046,2545513032424336043826134098311,422945898463374451348804851183086504432915747090439230574357160330,6228804262458833940564593271570169049979905713060759511440,2179001772729479231376625672593,51628966335563262546847321143261462405183521200589529645621652,1904778085318610824876962173640712801940938662669930417456057478299012763801756065,20852783340498275064686309718925731,8578357875264382548572253202275038384320550296408765584902602501489884020145484091189916873925041,15603942082168943161104620191987663663620557913311763005403443625384845621245531529727]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 323397951378730606814210783511231830161705074069643656527272963854720341405205401167938722158165709512023364742905410928137045570645801764441225808696431086179758327353822672970558530741573995599948450281504491131871046890965040136083555041067205337545156570778028109572844874107866677612772932872550583819943696605868175575733495041161737303124393031659212917149183952983303223595353927513723950575625044828394853146624945838018207416481591913605813076365448403147757503623895363509799703398463044914338681298090480419228295634280024450211637735921526846452837536572096508316242713051036058468336623994404441084821546666826927376502475968306581867691760822896826965902136298831644729197976439879501541557533132574864605335621529926623820962593223443541289146740555026662976726386399708100572668212368844998631223305858731262111198624102297285838980218097289988897965666490917184530931936026369156131106959992090178187807281206016543965977594121141596217179947290860119339723689475327185134197711325022572360747215661049290137004400408029966221642369634915455225465474096258388230376472156291421576211964302980618009852909993718700903176791734922784353015473412689491272384566081857364414251391188594705971842508314010414571336291473837280651077578527684433734641064266761224469491281905941976643570208539929577150077919498690782133815887073277855759640761574556296067271261904353630193490721424230529604102765574482854130422359526608090505896944881709080790661326700408544805056051505015345841865728072833592272857971732419650357283121873927181508308395790217007744984479370623306882222952253075119192733334554230181138407116536094515646421714452906065740216297753714358581613949980652868533804311730725813933464216760411650134978917625909335490144836288335802141649349642048448284590517538456908439694097113899940200115788105695806899253060947842720724121107712297029658158742518363328420307081268486748969370954281902579013626658857425960983463605574832721678068811072322946682124526118539134262729558871528917808941160596535165824713067514345775869177147707112971811978153274587890962397102102458024147605990643982364934063094915264070286427692298081640747142717840182302486205394681920681868575783315865511603394806458365103958988269661832076143949077728572854847285291726366299130327969152791301462810981658497397043699734342067045125138464205193788886280874074503771443782989150161437220860681482224408897250661416885482714670884589959764605935482239641923940851643651282952642447819099719192239679159584237295801733876226667787971512508285118635738553189073427082508984784427640202782499042275415015683629393636677541356553238853269061837652642655954130875460840308979865322473049801702456053949629370267784618530703712077517894364314124862715165986947546506784015800816486417523494492722425980018390449163875533795687788775956749632643505159832759965515267851826383758879234782599317458435739443258402929162350296102359846885968521063415081986328097781678461065976737249992708885926374784656102999538122406715150602510327056712504)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [36602447800010035339797,301058835699517911549026844,301054999299234111460876859,51628623005666408543476643460579595878298298363639318564872884,422944692671300104380339984303624364476138144184690758121541640891,3109852884902137712962876285803,291384920349360462299767696,51629088884306447090360741064847965910106498220305255148856233,6302292200999905418578335035677480285342260650071598965676,1285060426521840917223159052494453521687474,6302331123713072036144755644748127288444159678990916035507,2436553755900015486634059867060,28383337873165919941724495316478781299890500680816804993971948508526453686,232516304045709653980934358119770040481847889977359869673196502551663226430391,232516304018739832679182868018721795207070100520370733520527359802233668805567,295005056854223827994551233,28383216561632435429446274975634021285857514682376025182957633472499164119,422939670205163319671462852283133423865140250089278033094106817503,1822447234055403237280703488992,422945295886127782879610893497112897247566281795634615085714056170,1372167394649112762597458120581828032472043,1372176035442074700882658120015388145296364,15603905021462939930823628040157717761111807291101804002630531144846040308292879524859,8578349731100095478273504166669318739813416909788405124629788167518570473994881618173502845494271]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 40774153239329665733948421220185687291131000904778496488816493038072486789383232212505951722638487541803900415190847848279102797910972915340181388093219934470452989479094367462245046421502150112005371985265242886686325524794396765494350502515388634124549765384659481669146438505855591122868411128326448492713868678498515665190474663306890132611424854086795092917859755826359027247970225731700232215491159762289870802958642785097962062870484430263919303973145524588789640344437430376042801973659203387280416873122192519168400791207700575339353311817117422673848601201805400273845698807693125738867951023916024947767577910024428022445423934635821231376975911253504634532686080759685423002359807072251043042167347802813874109085369782146040323318178236566207395750234196729522833612088828768201899767646745159805460778048656829215362542135376217482455848289633357417307811521285398512327642671362492378510217175406366701152721770259735289264789959155739728810401339942051774107085554140245211164955925991578680774657569047046655600981654478059123405050771544913123613180235384315892737125715663122678348055978831130191097780045331542196426681577397050374665770456214388657349461756650192948772177145581407642457030149443299846304216512846947576633327352718159462603945936422856846636400427998933864428160373741464753359601959930510060255094584998154529757891827728502207751974996863145422341145155949528486044218243566595198874678296559938671500256472799535212239293132650419464698247466945532485208910606071556404838117920823133951613833210361221482641860398853259567977737323076465253793080663089270322576643127637895339191711917698602321584770747013721892197555989149834281702043892236849362082902756910148799362095665842603578658744974456467280787355079705748563780097875383213169253634956958694780079226800705771582975855399826460314735265377035893295409110378178850268053236675166743919369881284622558297738108030060418004647792367727465859046859910675708951777370641218083692516328598407504067797115801962188131922656334602192053779646348718749395365096798514909838353511470741632670101902784581936351277172855263019369194575735590553876842347894651102813153094866519208728816709414663191554674525197141371482029757761631829516771903401605369915837898448821767735210044232720899106975292447947481801289990179198773728348657863107729196752749897503925313951985901428295271904206359787891272775270826797470401218727755572789762752430192671694641645287765336571712901291206121201334291097756264156894365071303642344373324130068101416130221278704245582119532572525029426205699525525191759178805995979262473187465874029394654512170680199420762449001640266375895491774417435398237832347245556022880937478413827508413519718028658029558680039704840051435923391581131152617089491436898775159899508947608207019242366534460087116588678740032332303247252559542527571505644800290799456374400981774047397514015422321323133986409222140541551144529775286036405127352264758386404746960177472301569386976744277874436607421)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [295005499630151179220853785,295005499630151179220657180,28383351381112830991507898022492933492969246685722661924967169247417771086,1904773562742534375126048310157780429623933504998989706446948067610511897177400401,301049538378357577257624658,166168672528053819742415013560416150697,2545513033014703918377827083439,51628500406015466121103150156152421731319086357100854678693042,22432411854889262752954,51628377683645153412419897059311196929988196195476015818482876,37634672962157171811518,232515420460407710151387572827454706785263344557985016277086021281385404474561,6302292200999905342353752615515573230017844188219882480838,2525627403647438611418224436423,270830672514492581113636041,308303683483742931675686092,31288920815652421903565,422945898414334591849067182403129736512019474907974913860027327694,2139382854588404916955612619983,11374741344233143026665970424520516869722547410,1350403942564537838235371818387785034736851,280497946928776286155482324,297423793991242609478182101,31583672463447324009686,1361292982525184873510027553890273642751193,114733454310287781233566183637665365503833002550623,31731822944967077963106,379619974628471217819821425,51629137924163754798804209861180503679067532816478130131576255,422945898120044559610815648849803965096945106581260441190873212352,422945897874734513534190292410732825532836052601347919947916158404,85080734143383199721626390246577939910,3464746468121284255072042941816409320172099798416206945444947654124999,19229834001948184766542715505780170,28383418739840679510783856447972688977574001268440364029661331755919254999,51629137924161927921654088429612590373999945696114902536857050,19554303001731214255016497054393819,2357267558304716979222925649373,127826704231543356349183541974380115973955213307639406874683764245750757407838439357064671,51628794684087141151005766496471168774448519475355555814745568,422945898291722975227409009627110648402776925429173581118256227809,8578361949336335410248699025805156578689885503511310565758168711107268172173562302361626150741487,15603949490148777419662100878206732844653330899156305631257165376546523283273280693751,575684125400835920623419800334525099120007124847284851493301576418374988581598670621292757880506865198591]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 260501178004842571136595852852008048025873764798233949554139007785981299223908453554869307845304484504111211918998157611834336416041911636102786210089701958722529813234802559827566438000084735309523755182740708791786442765470588968157172336359978631509359577882110209053230542651464902288706878246570725468127565249358949585893640955934824936345563414730424587181984821136414230963499328631446751896558218922881181010733771542802614988357268738019683168723466224313530484090024445990127054616415599115190999065909922685834476308448382941100211001191146961187218501930146779408404819095512397059538046530352165180877726254069042148767040283911082557590507118125904771352737102962769148455981125143736549486743853176019910406710476421779342170771250906655306203640472006007970481744599457194723874450793926624315059953994625221559927337496881114139174555334774257042848893630474777011277139420357608251729239233765999295139750286018887200820187023622024716920773696637005652401193462721282030551710508161401223705182105707882809290763987425091215580486268777529956095730852829202722728279704953521104356122627680193062540346947749154509258309037448589584840458231329079615189942218022590091614019028694821181500883131180682652661828004462934479465979157566533602593157362856169140011350899100604003130291543496591768789897763557788607479328802272362823629872105274177993983218598131204497809051129779043334294542270702865390246549423674796406542722716672529355791681482187627981573806251395593853514870586992205655903586800570480538050496892317048836903699687146659592663057319126192538520001980833875475054008701332438035030272708641466163081217984102788353273347023522725790231861654492232148120308309906980520470718479102910310404969723423666537527258609840060806271708589460765978748974154037357402240341620175436160891086136002226029248251149051927670768828799357510009761622817425780115407604160753755013856042994945481299178841794848809942853932566765563568051514419018576736167498616055023961575337229092425493565783919713971088218982459125945545913439690411840477256564436177933292739904107548428522139304636441027478072917412395435020893181277691320693027802163951902305841355491833927256287653841738606048769311394900847731368884444727667398236825237635065709533120462422090196248892908747691088781008957791111147896641642736578809584018767148939865100764787186200497212509749990615975667652600262828732184571946030418241810939263914559113623458439449226676299473195802809693475024749013651241385420275414098699876918491729346465186264878377210892308881383782802439704145311590355735703360016016741743970537952190566697850437705818660750633506739484252802953456437345509519603676925269092554832971990852209237157579568931854360665431806881455052877071428035022443839217946614336298843653170655717906794041595327783445339947566703727657695062073211300421361811505436908887096304218585550008718965237797545661236446865596846443125037848830128176162754566033963949491149517340012559420004612800419658708523197457156149394926229688189)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [32026880723170248697562,163512407106055497607063043837954631388,232516966694255243734445340110777359539314160008751988527817401550289188988666,34535710009978527065914,422945898291699028156278707543410879883867772692171140138066126691,422944090486426177749676327959579377259200425357370274494901692260,422945897874812337035813184188464189001821699364016280633525708648,1904778989944415883857575332796171334999239326301017317545553110365849177369225127,422945898291684050687097872586235957971860635663325618310222849961,127827554267769279489791324741016965773624280589856208136503085320283457432759777780180957,28383418767814457827994930123162201803165763090623594852179159886905354231,51628623005671524958922281840228965760490133079835415458129912,8578361949337003247148182942338922784709521048196956626153575383168851478824009281021443004737535]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 361436485221085128194526714862501194479686297176025463816167862466599680578228478249723626987314637224017747336292124197954450554968576296732513819618516566684588712999617925929061522279725736476468925935643651755054106605821625761340135324045376340653413743995910207721470095514395018029581251300197223612762436122090501781167610739709980615995725439703903247240641946621437088354189284568379860020008863186439272375461062407460916249250237581411438725012535395933854119185820284901479288660019220097013573890927174220416207421071804936462842131091145910796197922975321183094444192475094055664526472385744068895012785722326381661216626306838788773715828626776678158611785882077299779200365831669533503928716123096196838836306544531219568380325394652844255657737983658777766363986413195867813864299310287351098285868554925971721023861423406191413333693701937169619434306261922811239983681804396432950257599183571744908347375481544531323120020996656692061473457242890314161181839518171089611485888233869519504518135623344055112993689361271670163357246769432013069986398019454139031417425482889084985866788985251964109539364668412230953476967397677862515913194772589641663671670369958133595709209393571820297950947659219283605045610907950810439191969909882500480040180463975092588876012412347494377615475943659408320352079125709992323162204793829598353159140870132313270718801305172932820917097067119820515969179765123908265792994993981793877081242026365028320773034847291757150156514657587504529253021985558209155954369106857396693329946208172956316384703905565182747758128792110873753425637681822784732824432791295043786645336015435622350904580409701230099955983428561711329359054037341376826543098340352074756937557982812332921424969217558735421729260039279650263505973971646616024047828893390548135471674109709998514977187869089328859218165270227275488002185086931987835924412129685970862110597833264095417692053378568552176986062664252333365962156582447673135542867875911294344883140240330198867410632425007645934994295691831264753660783621294553423129993982849846335814539781634468592177396180344289853740469088065196075337268612337617242412148486898558667094037473125190964705739674730886652767854170398567088079312686029080424428577615129563574315445106822199094741361768223678054587120110589506987016147080426809041975205522852703440606035630659514774310014377149635435069190356291434675301295670113902105324028043583908686493373749811844898359719472260516784409724841999698536052214670698385247247246107423752136259605924272877604304038270658725251691564252083842007834010450334594907751703858346953945987690601844723348034762604403759190112080542000200967986647248439088702836549153322578208566179139256923036105268118324151365169328927770076035831135972549458480802861460813817473263947507856976295666816103579001338436172648823928046902520)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [422945898291684050687276311214931427367085413893469118652018993316,270824769051853881242331307,422945898291725966554457990745999210202704399220789438286698260710,422945898291684062014137029764802744600259549774979108474842917095,19797890041791246993900453969012968,51628917295703762808987976414472188852719451028596778689931497,279289906697023172663290091,36749283285416058595565,769322778040946963642231353347157789802564587273627942,3464762922363192288567625025470924934419130266488846492569824772008352,8578337507392449916980860421848301308397705629607036766361023955216266070427705066367695902255526,422939670205163319671819713206970750450543560307583877052824955353,3109856503562993133414639053275,422939670205163319671819653292682804940777857923684664693324917215,310731571340718370383604192,2816296126555508167677410404749156509644725144862417543528297651820024080159255017,343786148153310896896051872921030265686546634695413763830232370573155748850155,8791627497945216998742076118210000928077531655195048233463558826132692650375499899805556504052992419989706978750850616958085233892806009501574703615]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 24698049507949916052433134520512655127352713058634098280611071922072343638616735771976228147796096261343223997974702261848250047872351482693400327047833727010489220067764189592490170075033925934869822695169725259525895781663759994592969643120479621335690211141035225227903059234518761224853909745131866409833138523616786691711661015266693286826096689572440033425985653162437345133428340787185046328749156195099145101668791561001022100740437663976961077238403663734083589436501539484490316724613747514872162645644533819397601121864615216575508899191698916642055955939394346106793567029396571021096673429559932326636297249911076524484860715925850876961352379689805578328214740884503130038234231710603675734624882184108408874873425389945231281905542318157587902951060452554496878537663174623343983190445882846409892465956913199307766929195202456984616325966222551950744862055676948947405474568995010131919094462922687025724043646755826539317285620837421359658351247697307967103483990964723281443690291041903276991774969499426852869640664519447545748202546910864218516014493957340951320327471423525319994815311956483793094095494234943591360898408643202545696647035929042706416957389833666284372873633732909534714340015986757127351658837249345658390256712513309186352112301458751988824186762124651234450282044809297049211972137757002975294340001067459092118092811729605067590437611409468634574202945246110620771547386203984165094168036213168831072739204803609789627656153584351189617838812058655118677124512773600349900793139887427699008333244435704069971973282124310193744926088705635644503284695358134484058790503481318066962509285390698637824465041211761417079975240164363861752131369506793383730179582562401325769354642243682974496357322411479608844131654507059439995683256958771277783191141778883380140136245179159915311491718171643817074574164377788756049159089791222893908130894593016914182541563627938167336779724491129933539050592357888448191815224046283044702381859144091973565066242359728589958369002445961677291986584081976379291185779166965776031645020372745393624153025774224843103671798648431279118299819081588713253718125490404231185386915781872374489325602708314471619209802581609451763793598263706867992002890319099991742614114860789554784708434688234567132673072181350423614869187164609787721011977110443075211831871165325803255586402269650983178629524547875255344306893102193508283806213285685723045492174545440743263722057787254698829104830697203400765039872216193261843248090126012115741956978207763669230097123843342996670137926713246529620575793886699603407714738888835168451141359259493737892234612258051140093379383498867475561089746517830506524449877709694633406288677362425165823196027090387573205001180624341859642905802704685909448362055194131512405593113041865695546957192283213226497551085229396)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [469074434423568045751544514,30992789678531565876365894257453763,769322778442371266251524039925631546589568926915373769,2525623776427347999349089086156,257528799168047884085930701,37634745028553745443534,51629137924163754977221048520086755817576083808444571110484695,769322778442371257611542067323678372714823035093134223,6302292201000173103759918329394813520232290179849114233759,769322778442371256279312195632438106196541162437979040,28383000801421942606424830652188453083406693523115131682780167603783773091,51628696580425455183472779511825533092503768547709076544301996,51628500406018754589039126142677230225867782901968000351349677,51628377710593418066001266908140137683057789613483479450659758,51628377710591225545838310897039063438961608823849648747588527,3464741530803358646574005431904748277834292919305502051600896707406768,3464741530803358646574005699546362421103369810480474037847808596126641,3464741530803358646574005699546357767426180710226605285694684527471538,3464741530803358646574005699513690660201770617734121323381234779171763,51628794645162600839678147555937964222930609929426117254327220,51628377710591225545838314886670162115659787895969765712079797,51628377710591225367465021734877582860782398580903383692880822,51628500406018754588952008537886375517607107026538290444381111,51628794684087141150864209030695876995913290855468002221894584,51628794645162600839678155532279494593401127532617946998123449,51628794645162600839678159519963481948148746244039127839157178,51628647525590677892786383155662279173413603180969619448802235,51628696565447985422758550832389355311289146163386556938595260,51628696565447985422758545514179297956991947641025691734911933,51628794684085313426389227857884443011515101141055695078960062,51628794684089333403320205385073182523162365279997486120709055,6302292201000173081980517618458966942703411497155668356032,6302292205750187207761191252336158239159214383859038563265,6302292200999905331454084104843847445301866185060290276290,51628377710592687136711293690935268459127861231896317416844227,6302379020410373597436083527934521983836914555626755861444,6302292200999905331456743209872524593901127365492892117957,51628377710591225010620426132304108042104370280288972604058566,51628500406018754588952012527517474194305286098658407408872391,422944692671216286530688303698004065223928624884716748668928928712,3464741530803358643580850569332791672538866888469256650485993416043465,5500252059768935681422971568058796006188609811274246341353157969193930,5284572486431730563065635447362638960799512655893921761504329087200203,640152901175659741622758169522959585121141412969711150912344566732,659898955863514214128617799713647791180934243357314109272527875021,3464749760737336968683708449657769036201221817618152570227433608719310,3464744824223934826061575683471467462714355031207006314988636205886415,28383189580287781232425881844715880358643345930206532245005413136712215504,232513542619161859924055830789794435040527192748147953045405352420451708709841,422942483401235405878817850471563340306907731383410395973665303506,3464721778320796000454665332637365437285682836371696142799496824105939,28383162620341114032734253959353032228685916594144737874214020863006485460,3464721783945201766978848858204317775617055201326803349718568933403605,232513542619161859924055830789794970323752819126825477197871043067499292535766,3464739885298801325369425358468495036524298454951317245703850598214615,28383000808003157195009108613307678516497366290583933942796191632594971608,28383162636802588093784072798190119721563339346117895598493039599662541785,51628377710591591010537736702822867172959284884700541416778714,1904774466815983974381249529098201436184325757859659424900931421496975186889419739,422943889202194157401104358904295294636066436155170658075966057436,3464749760737336968684073825072546280775063415217025815050723944967133,3464771149885390413316256481217352053987379801013111996056009062624222,422942081396894365671490515334520444894236563303286346351079467999,28383351367949999785541226211908230987489905847681648990283728814844292066,422942884865916493705037391558690948558771109282154131351631965155,3464754694839817204249721749259846396764783715061867774019366697184228,51628377710591225545832866380790921191838328464046520559086565,422939670720108760532089939346822699421581815169848804459473152998,3464754694839817213229553273725788905162623207242240300971331809061863,28383162620341114008214326767580397885399470641884593311860319337766071272,3464741531808479657744731236948224052832113388885810921280955627744233,3464741531808479573927246559160083769474875655847973809555445157604330,232513542619161859924055830791622025841712250468345777963824063714602907479019,3464749759331266179957457334000556027987764230810067055855970573757420,422941679662419220615216170299463649524912140976405448228244171757,3464721778320796003449648276626900804253245840219547897784997732297710,422943085733172027905966587923249124054765175053673766679548406767,20608195925187789342023578628697083,2515648913992262608798473726974,301053965705039256698661887]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 118276105678513509403926814332285069287812306504094842639125631990502413902242646714491804202748788575338678303923040865906845002978272173113475173996794250706471136426685357330614631875030023263673097877616409394667037491048642442459487687064773055811993285455794905837189486094160226743811583068994499090986532517361462437656738726667655499596308791675255345431850882031633720098749805390108048676704556784282079089910649799511815033510335190548684657738762774436917405481611431407766857344127412227335374858934306792456333338945140556206256497483667861826681062333804852675566212290940362961918847587445408071383811242591091616004280136224547984949278915483310600341654826896639568206835118480745189713249625188224802791934499114068584829346194023208725210291899330125961176769867343490487744960147596116498299828860423016055030388889777994210821010701645771562120998605976938010668099645013221391625907044770378330293547331876542606372134182708119307257558337712853161323777333279099445975477351019176259112925960577582197616077422635448294545621152202889453247301502812682072950068875891168709536511203029390970363913251714029492303106311374675434781207780389900472776022721888976294683649714061906405123907598158417543246553577326949114237796158893935215821086674214577948799072942898790295462572228848342861277230800561504356480709270056732100078379616713959469218463723609117192222090893748153893523075717792898638830529820384574417501512547348106356338466814794235819589084268191539927027202711571704151037623675389555132297388814018522752962831940428405355702365086113752951548507095599600046451658230277134010881187918299278097789269041327960852566445251640281916532966558259795291694228369646863233875934416517581638848817371251273722256341028373170637972445258506563713913266173777188292080382527656555527067489146949805615665035854060770801540146000163187701801734465624916249358641624852357722613895005454127486172428326284874382909336050111575096308894944749499383971279365338030421778480430840329672648946748992978640692225312012650285780883657824321931610993340576385207243811266932555066525308452618609489459943513225412470845515206521743535733228214296920478049989420425711416049405435114167633498768360910395702028228378300487799310731536707276503278519046075755311092657631561255356138579484709138490476443477928924176669951906042752560539727094819819668945115206800194893643431372426232053294673905723132726735462154000930092468827258996483208283214618693735316840217454728031260292610051178521009994872004556033949183507552150186256437199814852013425116504752708452271994508145099007596510553981537442220715827317259795684904827332261947256223871974647289066092770060041920509342923083676626027860475828033435364065472941354063072041222387540576792430918300983075083497964476649560273837401731530121021359794030336101119989384549639070491553891551942644127956812654409172282459281641154823868980365362742431790334119508925533032578542802795806796967843439868047149025303119620812553240970029722254372357377882353627694963225206351797982716419307464681232724986525705265075480068)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [3169277630613869799247730158609,299844891104318197011885122,422945697007493946938019546433549501128864075946001970072099105870,671417487764762656423702583991552246849188279014643713414563507279,645089414847623359749223077070634638769464505164506435600985762896,659898955863514214128617799713650793314309127955208654371123244114,28383000808003156729010721531957328494827984032951241943001059941473725524,28383000808003156729010721531957393838348732783755685769409326745515863125,28383000808003156729010721531065200678253277165378307001050062039963282518,232513542619161859924227494237807429774812293609261786567150883773536300575832,28383000808003156729010721532180423076380889890319654189094587097578089561,156175099952382793173841664660308494945607783316683991513281411873451900570614740508552282,2416734624242149630103517408348,3464721778320697842896816593272854015412336909196329971548230364572767,51628377770457621078886182037227440729281345860254382739565674,3464749760938204260135773528673636872231754222609415954660775896689771,3464721783945201769972003854629752880533147636158369119753319377415279,232513542619161859924055830789793810548871602078416086679780460622450387987569,28383108700447779633374950741192100374803690857170973238249814667046038645,2139382857244862179753859853430,1904774466815849171355698820193502325235630171209410844756751314306696254443105412,3464754694839817216222708626979477417029771852187251473323151516904694,422944693088150856444391205213667584149260011900231796700469931285,85080734083975371739830841334800854294,6302310171625420832580859412883198512772259665978764602647,6302310171625420832580859412744549228372297075190062689560,6302310171625420832580859899760064203555180262704725404953,37487819466751489387807,308303683645916501410688288,3486192698523052831414101716257,19960010633063415109118804873719074,28383000808003960835703666317626342647407013333883739501796142226185530660,301058836456188620181384485,3464749758326684676066266560893537844221531641472008257060305798212915,34387865826016434924859,51629137924162293475583720942266901407320330990737203127430648,212686864563107391414068152513990536697,51628377710591224698366429899074397481829094860826024642227706,3783299521305122719464814521852,232513542619161859924055830788332754964560282714146203836484348212757574266366,422939670720108760531242396684433147912470304461342863016967679487]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 129428661229671153750390172323131429077298759605067766432148565548601181637643529095939732232410333911747169301691800652395944386658784292405020443111124366423544829753574803910625477667738860644228727649180050251562104741653456833314481656818134775373934833825315105284752560109564623563183355104451143917931018317081635194385537109636861134644762002690915301468590925256079278176628928240594533428830123484727795424803278544440296628241024335707869024134393915738917771362951813689123473893131373853057059053882488725737146470663622630126288328649918372132915716097757974153797762941559798976387442936732594547981621019712472506816753737656609100084148918636399517720510727102672782879607866936737565417670597587471018784527855621873307733269208124078797068852896798269517571967451224952653363510424668067369220145143221353704227087977318404442115610828492697571931655499683866150927917729343567496070888076072970048087821288955998409443581330781135443375752865698075875149060128512818321996684423796611561576694718138056150774935568740618533034196041742961732966621096507677154129018353203662140275352490801581837117971796348410729907960594039985086779581902788977324879349114882311417465446538759458909757069328248669191911839850044886375705927121825643624280401390241979505022010706672326317963657715387461412789476295740840094571380341824582636497674312799943245781978585343716678182513905203168159507494805065716626287752368348062684501437270586528229657921636003363031261280057663514097292752770353329990807034827257173806200824595442626919266410102264058459257059684138875787141886341994236549831685812163203359933604525882049295291372860857836013487019544316173053653496941890864377148630727347088048104641909551656311802328898589699877630245705978981440727585088200378197405489788652373338386112832730338672424032506960191930332124761555309394053380390110119437459685382989075305711005860432896916436566007768093488185344458801142007783927248699793312974822995050352588773766724142310979814700697430294359414993368198867274761226476895230941634707165690347789378334594061755436844494749528438645684529751208975128393173167019575871474759060290051466505946539171223200209880644050090914439622768869408133051071198783165201125609190143202902896371345565630251860935204060948763696527977674404104538629986990831419232366008382527013765987809937402702658779627682390394397221310210694222512257179954551743554603866739291263457822439940443383162528498731562810590981664087690475273373821991868976729482769611195305694535151271313391182887957510425415316502770690435730823351401097946732467479603123395902567403497680622226337517934137025050351361121174210050471698295720380953660645942406211434512069004829455059723369553768436869710580781621982429397057996405238369336116633029463797485318089423607379234936758671359111794783815371435318141652317650378249420582465903075608069165942589609922695368215665773987290539921800203815219040254421946802102107397720606165416507217027082409633172870731398163328029421065358425119675959873626267323069)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [299846663649124513536060929,51628524925955447460551418251951018943421491693617887849623046,51628623005671524557481645677323945380327705757128255580548621,51628377710591225545838310898093748738351495685894905814461974,3109815400085126236027799711348,51628377773450776476752266600249128882929917299220399172497049,3464721778320697842896816593033259335400364963695826636579707889528501,422944692818431650387718136746737674491347569968830982116711739068,6302292200999905331461393804056080108769583348015581376194,51628377710591224475331738042827408251040426786954638726540996,28383000808003759968469089319960968664623026511148504475045893099989380813,769322779825169922371638728027859550209986284936802003,32470161148235592412885,297423793991242603572080343,22068024277871707647563658317737690,2832481768008691151386056273628,51628377710591224698366434552751586582082963612979148710883043,422943688334938624661766089963720659504038894843696008905704222438,769328625876217290540747327679024408085551693192638188,2416734624242149627904492613358,51628990804591831673441128389265006538992138594162252213792500,3464721778320697842896816593093157672609489561559716997995438444523329,13471261718412845546559947063283918494025330500,25680714168521618992966,3763492480381408793662777601870,51628623005672621085123057428063814691595171877063504637603663,60668924606755339347891605052419763208036484157031342838067025,6302385009644083379476242326634966455164729105638316978002,51628377710591225545794752095617191745806551066484261855833939,422941679662446159013395453514015031805813010361158009919399407447,3464754697251205202491333110360637771840623414169844276809765059702616,51628377773450776432036425376517460749827458586575566636199774,51628377761482905300870742553589169893630192058352474231025505,6302319151090499268298862022154561613526122228600236027746,6302337114773926408456709873679313509853891961072951111523,3464744824223861260283457407727781573641018693362221096721103820042084,6302292200999905440355076317066096055845151369176422428517,6302331125540216626416551074978869038526077411061389995878,6302292200999905440363052658596466526362754561006166224743,6302331123712492151435378263544884640336362998754247061352,6302331127732469082412905452284396287600501940545288810345,51628990831543750571623322193190766085877003557054242330914666,51628990831541922267279955893150544788400302483664939447627627,51629137969075336567294525104851353582392674843051899011084140,769333375756538615975231489654730736005365574973402990,6302385011105585016807145244838651287881012125294249521007,6302379023333376872097889364341891649269480594938620948336,6302337110022618790433920909033786031211867760699324116850,422942081396894365671490482667412246928483095539143683433269440371,28383418782628418389481934908889817573896719265816527234707478279422357364,422942081396894366036865897444656820770080694412388506723605688181,3464741530803358646574005654912204252203715542458617078334105695694711,6302379023333376872097889364341891649269480594938620948344,51629137939141223979617388964619475624542905687124324809322361,51629137924163754977221060485166958842184106985102838762188666,51629137966079622158900591552949794461169434305422473441455995,232516414204028696081670699451123652897854284200941646634544324570019101814652,6302385009644083379476242326634966455164729105638316978045,6302331123713071970810540059746564569011451856153402552190,3464721778320697914753008636830347623096833923335567699716401370378111,422942483401226426412758089404033896867295522540537629924121259904,51628990831541923248561754593930548649121742750312442295627649,3464754697050141676769826684014104963557978450761230467134356148072322,422940675326105639420374858129486625855698275175014467781664845699,3464734948785129349777215354373656661327396409036921939446319272570756,51628598500710840167999258151167012020358945856075763901411206,297422760919493896913399688,6302367041576151327328344176490729892433917928318364954508,6302292201000039277493372696894792414410903284777587978126,51628500406026427874059426626114452429040283513385999930371983,36750094003724708786064,232515751771187366251977085733969261128835416690847679736983912832904232578963,6302292208307815073090269655390937977235180509477376765844,3464757985848931864621103643343549126919821346120882329394047569768341,422939670720165633772269662759359737832190145011744849925294141335,6302292201000083878995735811979046052211609482528803401630,6302382007352917595758273331255207063890060950885081427872,28383297420076056822078156642507496695779147706480100299337857918617661345,51629137945127534686124767317581768699348800935635024505352098,232516966667288710629397219702285428536845301089158160829794175506165185523711]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 39871481379560920068615641787471194416075000736141509286854329570013248427601874009301305226415893088645260372183011134866815755843609683167490265502028643614058716387362980881360048676729091440566278334076587920994129879381908272667299257822601074875222084831301597445184737763000926695472450864749701316496156142164827488364873175661434912503798360731915059165423455588092708202031386617546747187550479181221784606737466791531878784251860918560225270551839390187240693440664115122291828669930292012981537810388329365741541441487364033256066571800914302618968764477220147033463689089133117598121673454597463086218556094770835745892974311158861892760101093269592901261530891900031857813022807852968102188855684189712059734069328221292743792991581113826752278624514664587214063460839843096380071803962890331891524320968075315294578053994208374051923917579863620237964823687055750786757831055478621282559194271944959867458887597835612201952688724680428831925198029242918636927776748184521612117915700537791073327381622098795755123352998112741941028401156175292192226903984255044808576182391434707564692817545980997543464801780273739860002047969885079024439557960854155419430383807405634793603977831763144117475461440963554085387801067156154866361952320462300486651109773646097747282434174519602945146596966601885990555708080718581774064728921410632001266534849564777018347800297981367811063825508891499476020549125148156578818793435344188883165611563722287282570654627668408514905212085866355480237928711905601903278265894864872570094619716080249257051890204630528136453590536334363222249495549752675807265092316213335318186489353460874708231638993960306840180074064593650437121480892607095440360592589062004466416054450232564296196620079874235851208130774058980504921580395169210528426558906986112571664103419531712188749938546319137946206360626651305949351737872871820218986204139370028320620390104941846284106725042377183209600884904148511773302358897437445262226043673983187711402686371353030173541268774276114792369646926971323739471798530211248083141278712041913272529980181968032221284473894106506322548773945350049695815448711604941719302537315211891001457077708612816761558469045827378424282941708577628018336240815485653732976865636478173145717171560269151699667655009767024655218748230918557199849528563323146184434639619219079899550407842393354233129904881773586108985191130575378708013442836945259211095619519807775559769858920577705153262701724105307268205210131872705685269177261798484290787472926482025729564293857063215410754708537369439148278639611252014277711629172808983298035672103688922500764770104717283999308837278621056998303547750249000328553732190730645141232852706529811409060744644035114052850279126927561989756450987868383792917290787719069601006963079698670798426927935575930547558417763904824264038036694595110851885941123667956945703222201443694319154386434113871789410611146320058906739128438999304770197880687363382402062128931137520139802471519614057611643336637200780033738700003374518128830460083205511024997003645742523972701882878210203409882353181826842584697174405438564775107500290453132030729248726027022809441880006392547373011772878380037731047795093352599600654619631470149549534006994571213598631426311936216355624118781690107718500769219845424029907187124772845546)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [15603808667061087889261021485941168760440568059861098894299301157451813095928419463426,6302292201000083878983770244998190956548342649527120834819,6302292200999905331440125506620946265326726656119440027910,696982703330798934585419044165379387535625,1047158846952187921099941937360119678746244410354311103242901735634125149787929681395272167700,3464738239794244001168765411862656526692159112534293715861346471260441,1904761800841354470252645049979315638031683022026959048050816819871886666399363359,3464754695844987279220074594885246878829200840612969720553859818860842,51628990804591831673343105797509954550422519795435268329058604,6302292200999905456688628225548735595346816914332188553517,51629064439218369482004175939460939824511020252425002976948535,6302376021042211088379920206702855428781449048607375110457,22067727163798470253404377688846651,6302292200999905424021522542601772980389806820873537990975,51628377710591224653764943490670694214480557207299950533030208,6302292200999905456688627900950896952973698400558326362433,769322778442371256279312195632438106196541162975539524,6302292200999905429466038547275819876936891595931897442734,51628377710591224965975354999854792450367698150681779681243599,6302292200999905331440125506620946266359888446035004895696,4197737527589908945,4233134566412855611073622082019888137235843888900371311150564952060370,28383162628575065356253825432424763485885435032446191913956247054702227923,1644441127735943058672994666559974536589780,232516303749074537588452936189415027336154628896577843060233205701372497768917,6302367041576151327312390925522520049151939674135841354198,422939670205187266742013438445486713483408988525041988229607076311,310731128745075759460102616,1904750943344854150026019584834145043757892951086785114614870355062296426807439833,51628377710591225501193239764589747847224198770436311914263002,51628966284663177819121390672905992934071069273880087487197674,259946060457370807347818987,15603897607149289959306895747169506841729997316758849013515159402715222245354458984942,51628966284663177819121368739994559902933691538920964348588527,467937456961415799788565385428756719129693700300524470336634430575609903632862840094424040032308575227506610483573247]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 75174729478758409993047962468694554973165352777492236050336159311085276350468510861932994524796059979592650986210396717513801012115515270365369500851180728842762889395284775461954744075693634022444535219307663008571725205216814041785477923323435195302994695539090519117576047277448573542096931775729867854081588837238656095079764133393600442448164105504134205854532621660727399029907098585522618245991320805487716578556799616172277327462729316861358665207574378333955538878479058212931744539423584171685468310901426683909488938870945104787589596475721379780771739413386971657847958568742741220428352377055582489710871868854281958420508953814594176181816416417827589872215660762109060935504655657825320583782480928615777564370982868223096229059748532768787296453353457995479700885723816637131432891759128396604452323426114717890708287401563686410647698628755657070782242005585619979926901580990694617412121246693457987651019515293018183051818303005637621989472700711359954948863132946654267028474049442476830122614953723196882338252796996382016654544398922775639403746923263570178490928644619412069333596986745765738357300935274627354192248821055757838939975949854165259596538999692839630616390211010254883489462912352070277542145353307540671461968820668742475885406404983128347370482316859101154254669210576310550161511631255304805196420067365006384614895789822738310631392412039523035571552866658943847951696926473605704338563228213628279797494431563776089110276110964042205062700246289867635006357645303710686143478567300344259834152397791424511906569620029818693430046594494158861150313605909356228399549601137389906832760159786668551589219162502480231523185637257328884450279147826317264156603551393614014360162894429767340627991731031475084478247721537142049177121911694143511782516510628280433373867280150783905457281355464353166411681322756021752286102449576490510303290786818434251569380191972727112826451142934685916819255144601614354547322543263415653789396972690543924452750095136833042784324602715254360473938048497462209576305952489955649758969302427384101012921714467078024000440050097193416885621540632621459869216326875922260613100045186420399320849197909314732999106214646744247164951238830403724262865644494654502948121758853175505126864991084957323263408314575644177356952275364526209892777351681423201952921696881405514369708095681253216465919657466578891746699457353333468842698804014489337710521696995450476422422216816576191795712000507022118568203194248330642290369294038730020465849087158176169349339425791830760912953880211766797864105875995958267500756072372819476875263823374968555667328811502919922960059841081796310961857634655711470739986965454259995498969128670767332005531730375822077915412385233867231315329753310679934642792504653796209128557591458897265377687155901683837483182566504378166352271866767784508633175271876892075105620042615930821035298010303578126423786518044182845634047994746449281199179193395851576116)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [6302292200999905331444778454108768661981743360037153026584,51628377710591224475195625096059349830292043495948319684702745,6302292200999905331440125506937861333235423235752502112794,35340406017346007289508849754811746083116663001976718583245305800809132571,31585856004691940589144339642372859629411368752106662436938533722409873948,51628377710591224475157508150238682860788458555386515587314205,6302292200999905331440125506620932965962065213692586799646,51628377710591224475157508150238682857161238140491082951668256,31585856004691940589144342200357634904257530130574693641531963827198407201,4071374886409951772305619768446730987009204386856259979168289598779938,42186938393362246566644127570502809330843418914650142748573350209768010275,4745373553088717767172295457876241916753917488033729172824420252529188,42186938393362246566644127570502820225196234528062263138708985853552505382,35340406017346007289508849754811746061848771680502820649111303083543802407,30039864823010854300758954329222713371257706511080206486667715974978286120,769322778442371256279312195632439729654141437514494507,318456628403427540571549243446147785635150494380813670946422708135448420430381,30039864823010854300758954329222648028402870030483485948703260653721498158,769322778442371256279312195632439139358331078808842939,51628696565457850960289276896877209562240679383705775883825857,127825672010801522253931744779971151346659260927908105372635839263787161549355421555897029,232513542619170092670862426057359522160580933922713844517273374475402536170184,28383122180421113184165940685759530759595841599445249460022737824390197965,28383000808003156729034672256039038666677262292899000617815806011163226842,422942081396894364209676569566856508411231458413221170962165019486,3464741530803358631598728191309910158935542143112190957767326320964476,165508845783011473904674285598345573247,3464741530803358631600920577575824880823313104822734819520008107733906,4715934909797960478431096819179302797819889471886626024843424051257855313562656475139144701561349554221560737,2592647117948479777472276186823008002583879989110325729186202200527000672326988391703043074375431287899527570048374551540,238974461833251211168823093759567286911026597926109873422163307289578581468912494331696482933598923147706387833514087372640695295]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 632999633754847444570053181043544893911128788055236903406815756750447170835835571303698525129035219710859306371106568321410962019866511802234101760528557607869405569407856694799801490864695349319564635428930470199081082347596546076878993562605714150926392844809754466239554282810687836542520355496101890740441718524502812835657028554740522195426246503802486946869220502346819324484667812101321143838127157619920108946062691092984575871469320027986433943938050436320687109068990705892297166360854941387793385835575222506624805381669965229785705097773810487230386208978814398478941723247590539135868845877177107829330720490579385126041282871638786557248223343955401950275012404423997856945300166980767697907492717084047661325765032459243533801010458876699791320012960729616315792252332755991053063053418505102386920290680519029574697782951043681391129954500276506169376487838851357758032110378373660342507711140463831936711514978079209435691679811131994073144934504800589247409923780700056949790800152984852218615657783035906818303186756696436675159427938121019209703691241254056415521932349476494234582763875461532693474506107965203384852298720031260841754145950846487207059523868050006859582381614915976139965557197359174020258927208023304388260470314879941938270218731141072434687212384019638923556444604644143363091543243997134335241961127213799264546443087675761197788513445484371060856584217461792122523635807279995421884484504720338481552756050253060519708699933431781145877190421249458094188555697702497198284530887024067421573715873209458267806249951190456863605296608850714082730743537997769361244654753852838856104934644204010427925957253566673729997651783225554377877182980898623058591921304614248519460549371753307430657324765764326263867710062382138395310454403860129886970706179426869631292868851682654046616479811211260255989768800750836422802448982699013174546900624435207936015609068616309533569262755376874674804318119711600689079290330827141492256231765483391877563719659060280979532537416954643378987654293557051794635368648201348805721125635695705627976150356990819350120574208764385082551013925805290171449143619266728698196859442776561840893923183946452805014503474146489979229255306280176445256746592775566351075423624816151990496687022040712383856122103734916159642518002526066183711520792749886342787875262150976111360244936655452414789174136352321819177535350204957297591372050382367610578525711063970987735971653206223577109668537735976372932063030055440279418212654109735215892914673500229251434247679220626857509101477721211863505704321880036169889222815031918981910579327726640748911786803184519007941127123984144691566330816751291477478896570502741221869983658860479150803345412915498986676780935332020734345858732503207012875132669534804126822760970087799694584450834677666319503074653805977155553629592252662142626082768435423548792950960623028144326293)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [93911471977828522495033227005912854760319966131584]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 385 s18 13312 (Replay.Compact.unpack 385 13312 4164489075763715429089018119179057541275130431169364113666978053256935024443891098106144348859444639685447813934433907141319220003257196981303184015030505976629557723169944135619590889641364138660091658702803376055250462347176246560761244468374612469017184130223402656813673062495392742190747157476438695184046894895018196681420036803243931426085154937271031774097680047667385295658283004347910671084460934658643957498848968767220959804321469919391676731846118578396187753054430565219049623236314654045190443870615096083233754364254696468952548588657388132889707025387038748533826703760195406112447911501249361245512406585953186201650118221357005012557978138083185927966059546505655468025118296760982602244645326507457390352350406270054865761730247631715928867329719927463788142131070307495073096111924498765402822326974919678430285551606913334747460290626496241254392174424272720500861873734763017594348496841897727980690122935987341539018026005570122553001372472008277002311945631073121935796963037493488441212150299783873714109370628210162179079468563850906299011686425727906706427490920220913077684342736211425753638165419321788390827768509029754480706242128994712310261409237708150274158029779887011484636459942038706055434962323770073881419554982194773801243914361162016747972827762999401716634845139582718505948022930898361796058357947153444425030101340232457021688569729648622446844446876709608606651092489273498662091913956731049372763149029625039505864729352249554604686804838954250495228817106168441956967297427249189513367069388041254250102439408155794473789289783872834690127544677553390594540004266964003946296478157801770812858479111008232726906908998887760206852554932803888819917286637762566019313067669368872578245040126276605237273349862655309963686134756854646474096085761115542781698907244518635510273913080814250797188128972753027382544990325670052629366289963025659143396652115378907304752805085348010988468239713100492470327906841233726137643977747517730343738589822721554426181072239572198027484089051704590699035747290405)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337520581971511939126372929953489411245445854011580923498201088 := by
  have h := step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))) 13696
  rw [show get s19 13696 = 231584178501592337520581971511939126372929953489411245445854011580923498201088 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have bit6 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 20 = true := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 14 = false := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 22 = false := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 60 = false := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178501592337520581971511939126372929953489411245445854011580923498201088 : Nat).testBit i → i=28 ∨ i=41 ∨ i=44 ∨ i=52 ∨ i=65 ∨ i=112 ∨ i=120 ∨ i=157 ∨ i=183 ∨ i=192 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337520581971511939126372929953489411245445854011580923498201088 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337520581971511939126372929953489411245445854011580923498201088 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337520581971511939126372929953489411245445854011580923498201088 : Nat).testBit i.val → i.val=28 ∨ i.val=41 ∨ i.val=44 ∨ i.val=52 ∨ i.val=65 ∨ i.val=112 ∨ i.val=120 ∨ i.val=157 ∨ i.val=183 ∨ i.val=192 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
