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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 2348867587))) (.fork (.fork (leaf 2348965891) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675))))) (.fork (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 10939850883) (leaf 9866141827))) (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (.fork (leaf 1089541) (leaf 37933755179011)))))) (.fork (.fork (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243))) (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))))) (.fork (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 7231862348606289805445)))) (.fork (.fork (leaf 1105927) (leaf 39033266823171)) (.fork (leaf 39033669476355) (.fork (leaf 39035280089091) (leaf 109410601984131)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 1122313))) (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 22541666230281) (.fork (leaf 40134926082057) (leaf 84122371432581))))) (.fork (.fork (.fork (leaf 110510650499205) (leaf 92919001325701)) (.fork (leaf 110512261243017) (leaf 7379454313395251101828))) (.fork (.fork (leaf 7379454317793297612932) (leaf 1138699)) (.fork (leaf 41232558546947) (.fork (leaf 41232692764675) (leaf 41233498071043)))))) (.fork (.fork (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (leaf 111610833232003))) (.fork (.fork (leaf 111611906973827) (leaf 1155085)) (.fork (leaf 81000834017453136398098442) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901))))) (.fork (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 95118293049477)))) (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 1171471) (.fork (leaf 25840603766799) (leaf 81605370723245044522893318)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 96217938927759) (leaf 7600770206283894702214)) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582))) (.fork (.fork (leaf 44533509398543) (leaf 82208726765350394861289480)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849055752) (leaf 114908697059469))))) (.fork (.fork (.fork (leaf 97316511015049) (leaf 114908697059465)) (.fork (leaf 114909770817679) (leaf 6493974569610265067656))) (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (.fork (leaf 7674638256168252833928) (leaf 1204243)))))) (.fork (.fork (.fork (.fork (leaf 12645793161219) (leaf 14844816416771)) (.fork (leaf 14844950634499) (leaf 83023128322179))) (.fork (.fork (leaf 85222151577731) (leaf 98416291111043)) (.fork (leaf 116008477155459) (.fork (leaf 85222285795459) (leaf 116008611373187))))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 7748434236364146507923) (.fork (leaf 1220629) (leaf 46730922074117)))) (.fork (.fork (leaf 83417800140907063963435012) (leaf 83418980840616371656237074)) (.fork (leaf 86321931657363) (.fork (leaf 99516071190675) (leaf 117108257235091)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 99516339626131) (leaf 117108525670547)) (.fork (leaf 117110136283283) (leaf 86321931657349))) (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))))) (.fork (.fork (.fork (leaf 99516339626117) (leaf 117108525670533)) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 1237015)))) (.fork (.fork (leaf 87421443301523) (leaf 100615582834835)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 118209782161559)))))) (.fork (.fork (.fork (.fork (leaf 100615985488019) (leaf 118209782145171)) (.fork (leaf 118209782210711) (leaf 7895918115861830975622))) (.fork (.fork (leaf 1253401) (leaf 84626873552489231146975240)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))))) (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 101715631349911)) (.fork (leaf 101715094462601) (.fork (leaf 119309428007063) (leaf 101715631349909)))) (.fork (.fork (leaf 101715094446217) (leaf 119307280490633)) (.fork (leaf 6789122479188201341064) (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (leaf 1269787))) (.fork (.fork (leaf 32437673615379) (leaf 50031738740763)) (.fork (leaf 85232590831888008332066826) (.fork (leaf 85232590957988797898440714) (leaf 87421711769747))))) (.fork (.fork (.fork (leaf 102815008792731) (leaf 120407194837147)) (.fork (leaf 102814874558611) (leaf 120407060603027))) (.fork (.fork (leaf 120409073885339) (leaf 102815008776339)) (.fork (leaf 120407194820755) (.fork (leaf 120409073901723) (leaf 120409073868947)))))) (.fork (.fork (.fork (.fork (leaf 8043618172539877081226) (leaf 88521223397517)) (.fork (leaf 103914654638235) (leaf 121506840682651))) (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797))))) (.fork (.fork (.fork (leaf 121508719730843) (leaf 88521223348365)) (.fork (leaf 103914654638229) (.fork (leaf 121506840682645) (leaf 121506840682637)))) (.fork (.fork (leaf 103914386137229) (leaf 121506572181645)) (.fork (leaf 121508719730837) (.fork (leaf 6936696433977169445004) (leaf 8117288054694580748428)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724)) (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572))) (.fork (.fork (leaf 1302559) (leaf 52229017165851)) (.fork (leaf 86440483642843358226989070) (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582))))) (.fork (.fork (.fork (leaf 105014166282395) (leaf 122606352326807)) (.fork (leaf 122608365609119) (leaf 87421577519247))) (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 105014031999119) (leaf 122606218043535)))))) (.fork (.fork (.fork (.fork (leaf 122608365592719) (leaf 7010483411371519295630)) (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104910))) (.fork (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)) (.fork (leaf 1318945) (.fork (leaf 18144022437905) (leaf 35736342749209))))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 35736342749201)) (.fork (leaf 53328528793617) (.fork (leaf 53330676293663) (leaf 35736342700049)))) (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 88521357631641) (.fork (leaf 88521357631633) (leaf 88521357598865)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 88521223381137) (leaf 8265006124671624741008)) (.fork (leaf 54428711542787) (leaf 87650737709102135901454371))) (.fork (.fork (leaf 91820295217283) (leaf 94019318472835)) (.fork (leaf 124805644050563) (.fork (leaf 94019452690563) (leaf 98417499201667))))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 8338730055520019054755) (leaf 1351717))) (.fork (.fork (leaf 55528088969251) (leaf 55528088969221)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 95119098552483) (leaf 99517145063587)))))) (.fork (.fork (.fork (.fork (leaf 125905424130211) (leaf 99517413499043)) (.fork (leaf 125905692565667) (leaf 125906229436579))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349))))) (.fork (.fork (.fork (leaf 125905424130181) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 125906229436549)))) (.fork (.fork (leaf 6641602578041397330052) (leaf 8412526040113757855906)) (.fork (leaf 8412490009117514285188) (.fork (leaf 8412526037914533249156) (leaf 8412526040113757855876)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 25841275035683)) (.fork (leaf 56627600613411) (leaf 56628003282983))) (.fork (.fork (leaf 100616656707747) (leaf 100617059377319)) (.fork (leaf 127005875314855) (.fork (leaf 100617059360931) (leaf 127005875298467))))) (.fork (.fork (.fork (leaf 127005875364007) (leaf 8486285992611741450374)) (.fork (leaf 1384489) (.fork (leaf 57727112241189) (leaf 26940786663433)))) (.fork (.fork (leaf 31338833174537) (leaf 57727112241161)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347826477860678582280)))))) (.fork (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 101716168335525)) (.fork (leaf 101716705222823) (leaf 101716168335497))) (.fork (.fork (leaf 128105521160359) (leaf 128104447385737)) (.fork (leaf 6789194545579406164104) (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240))))) (.fork (.fork (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)) (.fork (leaf 1400875) (.fork (leaf 32438747488291) (leaf 58827831894059)))) (.fork (.fork (leaf 90068884478223274941366282) (leaf 96218878664867)) (.fork (leaf 102816082665643) (.fork (leaf 129204361732267) (leaf 102815948431523)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 129204227498147) (leaf 129205167038635)) (.fork (leaf 102816082649251) (leaf 129204361715875))) (.fork (.fork (leaf 129205167055019) (leaf 129205167022243)) (.fork (leaf 6862972516324592599178) (.fork (leaf 8633859947400709554314) (leaf 8633913990596238000266))))) (.fork (.fork (.fork (leaf 8633913991695749628042) (leaf 97318390292645)) (.fork (leaf 97318390292621) (leaf 130304007577771))) (.fork (.fork (leaf 103915460059301) (leaf 95119232770189)) (.fork (leaf 130303739125925) (.fork (leaf 130304812884139) (leaf 130303739125901)))))) (.fork (.fork (.fork (.fork (leaf 103915728511141) (leaf 97318390243469)) (.fork (leaf 130304007577765) (leaf 103915460010125))) (.fork (.fork (leaf 130303739076749) (leaf 130304812884109)) (.fork (leaf 6936768500368374268044) (.fork (leaf 8707709976289488486564) (leaf 8707655931444491223180))))) (.fork (.fork (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132)) (.fork (leaf 8707709976289488437388) (.fork (leaf 1433647) (leaf 61026184060943)))) (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 97318524510375)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131403519221927) (leaf 96218744414351)) (.fork (leaf 131403384971431) (leaf 105015105904783))) (.fork (.fork (leaf 131404458746027) (leaf 7010555477762724118670)) (.fork (leaf 8781505959783715651750) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))))) (.fork (.fork (.fork (leaf 1450033) (leaf 35737416622121)) (.fork (leaf 26941189333009) (leaf 35737416622097))) (.fork (.fork (leaf 35737416572945) (leaf 97318524526761)) (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 132503030849681)))))) (.fork (.fork (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 132503030833297) (leaf 8855301943827497287824))) (.fork (.fork (leaf 1466419) (leaf 63225878437923)) (.fork (leaf 63225878437907) (.fork (leaf 133602945179827) (leaf 133603213615283))))) (.fork (.fork (.fork (leaf 133602810945699) (leaf 133602810945683)) (.fork (leaf 133603213631667) (.fork (leaf 133602945163427) (leaf 133602945163411)))) (.fork (.fork (leaf 133603213598883) (leaf 133603213598867)) (.fork (leaf 103916265447589) (.fork (leaf 101716973625493) (leaf 6936804533563976614036)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)) (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012))) (.fork (.fork (leaf 9002857885867424645268) (leaf 105015777091751)) (.fork (leaf 105015777091735) (.fork (leaf 135802505339063) (leaf 101717107859607))))) (.fork (.fork (.fork (leaf 105015642841255) (leaf 7010591510958326464662)) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142))) (.fork (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)) (.fork (leaf 9076653868811560468630) (.fork (leaf 1515577) (leaf 35737953443865)))))) (.fork (.fork (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 66524279021593) (leaf 101717107974313))) (.fork (.fork (leaf 101717107974297) (leaf 136901614297269)) (.fork (leaf 101717107875993) (.fork (leaf 136901614297257) (leaf 136901614297241))))) (.fork (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136901614280857) (.fork (leaf 136901614182553) (leaf 9150449853405299277976)))) (.fork (.fork (leaf 1531963) (leaf 33539064487963)) (.fork (leaf 32439015923739) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 94905178115550791936065562) (leaf 94905178124557991190806554))) (.fork (.fork (leaf 103916399583387) (leaf 105015911211163)) (.fork (leaf 138001528610987) (.fork (leaf 102816351084699) (leaf 7010609527555859234970))))) (.fork (.fork (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)) (.fork (leaf 9224227824150619963546) (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)))) (.fork (.fork (leaf 1548349) (leaf 68723839311931)) (.fork (leaf 95509714816837451367415836) (.fork (leaf 103916399665325) (leaf 103916399665309)))))) (.fork (.fork (.fork (.fork (leaf 139100906021045) (leaf 103916399599773)) (.fork (leaf 139100906021037) (leaf 139100906021021))) (.fork (.fork (leaf 103915996946589) (leaf 139100905971885)) (.fork (leaf 139100905971869) (.fork (leaf 139100905906333) (leaf 1564735))))) (.fork (.fork (.fork (leaf 35738356244527) (leaf 35738356244511)) (.fork (leaf 69823350956091) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (leaf 69823216705567)) (.fork (leaf 69823216607263) (.fork (leaf 105015911309487) (leaf 105015911309471)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140200551866551) (leaf 105015911243935)) (.fork (leaf 140200551866543) (leaf 140200551866527))) (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 140200551833759) (.fork (leaf 140200551768223) (leaf 35738356260913))))) (.fork (.fork (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)) (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160))) (.fork (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)) (.fork (leaf 1613893) (.fork (leaf 55531042054213) (leaf 55530236715013)))))) (.fork (.fork (.fork (.fork (leaf 55531042086981) (leaf 55531042021381)) (.fork (leaf 97926681115943860034904130) (leaf 97926681079912863791333380))) (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973))))) (.fork (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 125907840311429) (.fork (leaf 125908377182341) (leaf 7822338331541218279556)))) (.fork (.fork (leaf 8412634141899923931268) (leaf 8412670170696942895236)) (.fork (leaf 70) (.fork (leaf 198) (leaf 6912794631)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)) (.fork (leaf 14430052551) (leaf 15503794375))) (.fork (.fork (leaf 13490512007) (leaf 14430101703)) (.fork (leaf 15503843527) (.fork (leaf 15503909063) (leaf 14430036103))))) (.fork (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 40136939708425) (.fork (leaf 57729796874311) (leaf 57730333745223)))) (.fork (.fork (leaf 114912455614661) (leaf 119310502125765)) (.fork (leaf 128106595147973) (.fork (leaf 110514274869385) (leaf 119311039013063)))))) (.fork (.fork (.fork (.fork (leaf 114912455614601) (leaf 128107668906183)) (.fork (leaf 119310502125705) (leaf 128106595147913))) (.fork (.fork (leaf 8560262142083443753096) (leaf 74)) (.fork (leaf 202) (.fork (leaf 6107537483) (leaf 7181393995))))) (.fork (.fork (.fork (leaf 817072465783336024931681452042) (leaf 13893214411)) (.fork (leaf 14698520779) (.fork (leaf 15772262603) (leaf 13758980235)))) (.fork (.fork (leaf 15772278987) (leaf 15772377291)) (.fork (leaf 14698504331) (.fork (leaf 15772246155) (leaf 70730204155725631133859978)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1679437) (leaf 59928820162635)) (.fork (leaf 51132458688581) (leaf 59928551710789))) (.fork (.fork (leaf 59929625469003) (leaf 114912724082885)) (.fork (leaf 121510062301387) (.fork (leaf 114912724082829) (leaf 121509793849541))))) (.fork (.fork (.fork (leaf 130305886871749) (leaf 112713566560397)) (.fork (leaf 130306960629963) (leaf 121509793849485))) (.fork (.fork (leaf 130305886871693) (leaf 8707854109071898083468)) (.fork (leaf 1695823) (.fork (leaf 44535523139655) (leaf 52232104534087)))))) (.fork (.fork (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 114912858300615) (leaf 122609439695047))) (.fork (.fork (leaf 131405532717255) (leaf 113813078204559)) (.fork (leaf 1712209) (.fork (leaf 53331750363153) (leaf 101553901283135817486237712))))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 132505178579089)) (.fork (leaf 132505178546321) (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360)))) (.fork (.fork (leaf 102157552558725185994768402) (leaf 133605092925651)) (.fork (leaf 133605361361107) (.fork (leaf 133604958691475) (leaf 133605361377491)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133605092909203) (leaf 133605361344659)) (.fork (leaf 8043744303020015894674) (leaf 102762974726248130400632900))) (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 121510330671253))))) (.fork (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)))) (.fork (.fork (leaf 9003002018649834291348) (leaf 52232775721031)) (.fork (leaf 52232641372183) (.fork (leaf 119311441748167) (leaf 122610110881991)))))) (.fork (.fork (.fork (.fork (leaf 135804250415303) (leaf 119311441649815)) (.fork (leaf 122609976631495) (leaf 118211661586583))) (.fork (.fork (leaf 122609976533143) (leaf 135804116066455)) (.fork (leaf 9076798002144061571222) (.fork (leaf 1777753) (leaf 53332287348821))))) (.fork (.fork (.fork (leaf 66526963769431) (leaf 66526426882073)) (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377)))) (.fork (.fork (leaf 66526426865737) (leaf 66526426865689)) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66526426767385) (leaf 136903762043093)) (.fork (leaf 119311441764505) (leaf 136903762043033))) (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 9150593986187843240136))))) (.fork (.fork (.fork (leaf 8265118743802991411352) (leaf 9150593986187843141784)) (.fork (leaf 1794139) (leaf 52233044189259))) (.fork (.fork (leaf 51133398212635) (leaf 122610379350219)) (.fork (leaf 121510733439179) (.fork (leaf 121510733373595) (leaf 122610245066955)))))) (.fork (.fork (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 138003407790235) (leaf 9224371956933029675162))) (.fork (.fork (leaf 1810525) (leaf 53332555817045)) (.fork (leaf 68725987057755) (.fork (leaf 68725718605909) (leaf 53332555767885))))) (.fork (.fork (.fork (leaf 68725987057749) (leaf 68725987057741)) (.fork (leaf 105180088500219139439820828) (.fork (leaf 139103053766869) (leaf 121510733455517)))) (.fork (.fork (leaf 139103053766813) (leaf 139103053717709)) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9298167940976811344076) (leaf 1826911)) (.fork (leaf 69825498701915) (leaf 53332690034719))) (.fork (.fork (leaf 69825498701911) (leaf 53332690001951)) (.fork (leaf 69825498701855) (.fork (leaf 69825364451359) (leaf 69825364418591))))) (.fork (.fork (.fork (leaf 105784551419033653416149022) (leaf 105785658223678075989245982)) (.fork (leaf 140202699612375) (leaf 122610245099679))) (.fork (.fork (leaf 140202699612319) (leaf 140202699579551)) (.fork (leaf 9371954918371161194702) (.fork (leaf 8265145767599913156766) (leaf 9371954918371161129118)))))) (.fork (.fork (.fork (.fork (leaf 9371954918370892693662) (leaf 53332690051161)) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))) (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 1859683) (.fork (leaf 63228831637603) (leaf 63229100073059))))) (.fork (.fork (.fork (leaf 63228697403427) (leaf 133606166798563)) (.fork (leaf 133606435234019) (.fork (leaf 133606032564387) (leaf 133606435250403)))) (.fork (.fork (leaf 133606435217571) (leaf 8634112179769926238370)) (.fork (leaf 1876069) (.fork (leaf 59930162520133) (leaf 59930430971941)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)) (.fork (leaf 107598678058756990325784612) (leaf 107598678076773038304034852))) (.fork (.fork (leaf 125909316706469) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092))))) (.fork (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 1892455) (leaf 61029942616135))) (.fork (.fork (leaf 61029808136231) (leaf 108203214782563847118798886)) (.fork (leaf 135805324288199) (.fork (leaf 128108608413863) (leaf 131407143526599)))))) (.fork (.fork (.fork (.fork (leaf 127008828350631) (leaf 135805726941383)) (.fork (leaf 131407143297191) (leaf 135805189808295))) (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 66527500755045) (.fork (leaf 57731273498665) (leaf 66527500754985))))) (.fork (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 132506789404901)))) (.fork (.fork (leaf 136904835916005) (leaf 136905372803303)) (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 136905372803301)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899593) (leaf 136905372803273))) (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (.fork (leaf 9150634525732254580904) (leaf 1925227))))) (.fork (.fork (.fork (leaf 61030211084363) (leaf 59930564976683)) (.fork (leaf 61030076604459) (.fork (leaf 130307900334283) (leaf 130307900137643)))) (.fork (.fork (leaf 131407411962059) (leaf 131407411765419)) (.fork (leaf 129207851638955) (.fork (leaf 138004481532075) (leaf 9224444023324234498218)))))) (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 68726792478821)) (.fork (leaf 68726792429645) (leaf 110016382146554406048989228))) (.fork (.fork (leaf 110016824881924623630434348) (leaf 132507057873125)) (.fork (leaf 139104396091627) (.fork (leaf 132507057873069) (leaf 139104127639781))))) (.fork (.fork (.fork (leaf 130307900350637) (leaf 139104127639725)) (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917)))) (.fork (.fork (leaf 139104396091597) (leaf 139104396091565)) (.fork (leaf 132507057627309) (.fork (leaf 139104127590605) (leaf 139104127590573)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 9298240007368016167116) (leaf 9298226494919463764140))) (.fork (.fork (leaf 1957999) (leaf 69826438324271)) (.fork (leaf 69826438291503) (.fork (leaf 110621361578709332567834702) (leaf 110620845065368920025317422))))) (.fork (.fork (.fork (leaf 110621361578709332567638062) (leaf 132507192090855)) (.fork (leaf 140203907735787) (leaf 132507192090799))) (.fork (.fork (leaf 140203907735783) (leaf 132507192058031)) (.fork (leaf 140203907735727) (.fork (leaf 140203773485231) (leaf 140203773452463)))))) (.fork (.fork (.fork (.fork (leaf 8855513644349823500462) (leaf 9372026984762097385646)) (.fork (leaf 9372022478413690945710) (leaf 141303419363565))) (.fork (.fork (leaf 141303419363561) (leaf 141303419363505)) (.fork (leaf 141303419347177) (.fork (leaf 141303419347153) (leaf 141303419314385))))) (.fork (.fork (.fork (leaf 141303419314353) (leaf 141303419117745)) (.fork (leaf 8892402629997261095088) (.fork (leaf 114) (leaf 242)))) (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679267) (.fork (leaf 7852679251) (leaf 7852679219)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (leaf 7986896947))) (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 8255332403) (.fork (leaf 7718330451) (leaf 7718330419))))) (.fork (.fork (.fork (leaf 916112505662633731795905560626) (leaf 16577896691)) (.fork (leaf 16846332147) (leaf 16443662563))) (.fork (.fork (leaf 16443662547) (leaf 16443662515)) (.fork (leaf 16846348531) (.fork (leaf 16577880275) (leaf 16577880243)))))) (.fork (.fork (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (leaf 16309313747))) (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (.fork (leaf 2007157) (leaf 68727597867123))))) (.fork (.fork (.fork (leaf 66528306159717) (leaf 66528306159701)) (.fork (leaf 68727329415269) (.fork (leaf 68727329415253) (leaf 64329148571733)))) (.fork (.fork (leaf 139104933028083) (leaf 136905641320677)) (.fork (leaf 136905641320661) (.fork (leaf 136905641320629) (leaf 139104664576229)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 134706483732693) (leaf 134706483732661))) (.fork (.fork (leaf 134706483601589) (leaf 9298276040562678857908)) (.fork (leaf 2023543) (.fork (leaf 69827109511283) (leaf 66528440377447))))) (.fork (.fork (.fork (leaf 66528440377431) (leaf 69826975260775)) (.fork (leaf 69826975260759) (leaf 136905775538391))) (.fork (.fork (leaf 136905775538359) (leaf 140204310421719)) (.fork (leaf 140204310421687) (.fork (leaf 135805995376823) (leaf 135805995245751)))))) (.fork (.fork (.fork (.fork (leaf 2039929) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 141303956283625) (leaf 141303956283609))))) (.fork (.fork (.fork (leaf 141303956185305) (leaf 141303956185273)) (.fork (leaf 9187586568371679461560) (.fork (leaf 2056315) (leaf 69827377979507)))) (.fork (.fork (leaf 68727732068411) (leaf 69827243696235)) (.fork (leaf 69827243696187) (.fork (leaf 67627683373115) (leaf 140204713140467)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139105067229419) (leaf 139105067229403)) (.fork (leaf 139105067229371) (leaf 140204578857195))) (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 138005018665147) (.fork (leaf 138005018534075) (leaf 9372081034554964132026))))) (.fork (.fork (.fork (leaf 2072701) (leaf 68727732019293)) (.fork (leaf 68726792364093) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)))) (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792886373586534460)) (.fork (leaf 141304224768221) (.fork (leaf 141304224719085) (leaf 141304224719069)))))) (.fork (.fork (.fork (.fork (leaf 9335178535360133824700) (leaf 2089087)) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966))) (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 141304358985951) (leaf 141304358887647))))) (.fork (.fork (.fork (leaf 141304358887615) (leaf 141304358756543)) (.fork (leaf 9408965512754617893054) (.fork (leaf 2105473) (leaf 70927023841401)))) (.fork (.fork (leaf 70927023841345) (leaf 70927023808609)) (.fork (leaf 70927023808577) (.fork (leaf 70927023611969) (leaf 70926889590881)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 70926889394241)) (.fork (leaf 70926620958785) (leaf 141304359002353))) (.fork (.fork (leaf 141304358969585) (leaf 141304224751857)) (.fork (leaf 9482770506747171700960) (.fork (leaf 9482770506747171700928) (leaf 9482770506747171569856))))) (.fork (.fork (.fork (leaf 9482770506746634698944) (leaf 9482770504547611443392)) (.fork (leaf 9482761497348356702400) (leaf 3162371))) (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3219847) (.fork (leaf 3227907) (leaf 3252619)))))) (.fork (.fork (.fork (.fork (leaf 3260675) (leaf 3285391)) (.fork (leaf 3293443) (leaf 3416479))) (.fork (.fork (leaf 3424517) (leaf 3449251)) (.fork (leaf 3482023) (.fork (leaf 3514795) (leaf 3547567))))) (.fork (.fork (.fork (leaf 3178765) (leaf 3244301)) (.fork (leaf 3162383) (.fork (leaf 3440913) (leaf 3457297)))) (.fork (.fork (leaf 3195157) (leaf 3277077)) (.fork (leaf 3408153) (.fork (leaf 3424537) (leaf 3490073)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3522841) (leaf 3244315)) (.fork (leaf 3277083) (leaf 3359007))) (.fork (.fork (leaf 3473695) (leaf 3490079)) (.fork (leaf 3522847) (.fork (leaf 3391779) (leaf 3195173))))) (.fork (.fork (.fork (leaf 3424553) (leaf 3457321)) (.fork (leaf 3195179) (leaf 3326251))) (.fork (.fork (leaf 3359023) (leaf 3457327)) (.fork (leaf 3359035) (.fork (leaf 3391803) (leaf 3440955)))))) (.fork (.fork (.fork (.fork (leaf 3522875) (leaf 3178813)) (.fork (leaf 3195197) (leaf 3326269))) (.fork (.fork (leaf 3350935) (leaf 3375425)) (.fork (leaf 3408193) (.fork (leaf 3440961) (leaf 3473729))))) (.fork (.fork (.fork (leaf 3506497) (leaf 3522881)) (.fork (leaf 3547567) (.fork (leaf 3195205) (leaf 3211591)))) (.fork (.fork (leaf 3227975) (leaf 3162443)) (.fork (leaf 3195211) (.fork (leaf 3244363) (leaf 3260747)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3293515) (leaf 3342667)) (.fork (leaf 3178833) (leaf 3244369))) (.fork (.fork (leaf 3227987) (leaf 3391829)) (.fork (leaf 3424597) (.fork (leaf 3178845) (leaf 3244381))))) (.fork (.fork (.fork (leaf 3211615) (leaf 3244383)) (.fork (leaf 3318163) (leaf 3375457))) (.fork (.fork (leaf 3408225) (leaf 3440993)) (.fork (leaf 3473761) (.fork (leaf 3490145) (leaf 3514795)))))) (.fork (.fork (.fork (.fork (leaf 3539297) (leaf 3391845)) (.fork (leaf 3424613) (leaf 3457381))) (.fork (.fork (leaf 3457383) (leaf 3539303)) (.fork (leaf 3178861) (.fork (leaf 3244397) (leaf 3309933))))) (.fork (.fork (.fork (leaf 3211631) (leaf 3244399)) (.fork (leaf 3285391) (.fork (leaf 3309935) (leaf 3482023)))) (.fork (.fork (leaf 3359091) (leaf 3252619)) (.fork (leaf 3375481) (.fork (leaf 3408249) (leaf 3424633)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3449251) (leaf 3473785)) (.fork (leaf 3506553) (leaf 3539321))) (.fork (.fork (leaf 3187075) (leaf 3219847)) (.fork (leaf 3375485) (.fork (leaf 3391869) (leaf 3416479))))) (.fork (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3506557) (.fork (leaf 3539325) (leaf 3359103)))) (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3441023) (.fork (leaf 3473791) (leaf 3506559)))))) (.fork (.fork (.fork (.fork (leaf 3539327) (leaf 67)) (.fork (leaf 195) (leaf 90119))) (.fork (.fork (leaf 1138695) (leaf 1105931)) (.fork (leaf 1138823) (.fork (leaf 9663807495) (leaf 9664782352))))) (.fork (.fork (.fork (leaf 10200743943) (leaf 10201653272)) (.fork (leaf 10603446279) (.fork (leaf 10604306462) (leaf 11543085063)))) (.fork (.fork (leaf 11543830572) (leaf 11677319175)) (.fork (leaf 11678048302) (.fork (leaf 12080021511) (leaf 12080701492)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12482723847) (leaf 12483354682)) (.fork (leaf 1695751) (leaf 1105999))) (.fork (.fork (leaf 1695879) (leaf 14227767303)) (.fork (leaf 14228185172) (.fork (leaf 15033171975) (leaf 15033491552))))) (.fork (.fork (.fork (leaf 15301640199) (leaf 15301927012)) (.fork (leaf 16107044871) (leaf 16107233392))) (.fork (.fork (leaf 16912449543) (leaf 16912539772)) (.fork (leaf 17046683655) (.fork (leaf 17046757502) (leaf 9663807499)))))) (.fork (.fork (.fork (.fork (leaf 9664815120) (leaf 10200743947)) (.fork (leaf 10201686040) (leaf 10603446283))) (.fork (.fork (leaf 10604339230) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070))))) (.fork (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12482723851) (.fork (leaf 12483387450) (leaf 1695755)))) (.fork (.fork (leaf 1138767) (leaf 1695883)) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 15033171979)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15033524320) (leaf 15301640203)) (.fork (leaf 15301959780) (leaf 16107044875))) (.fork (.fork (leaf 16107266160) (leaf 16912449547)) (.fork (leaf 16912572540) (.fork (leaf 17046683659) (leaf 17046790270))))) (.fork (.fork (.fork (leaf 83572547584016) (leaf 86871082516496)) (.fork (leaf 94567664025616) (.fork (leaf 95667175669776) (leaf 98965710602256)))) (.fork (.fork (leaf 102264245534736) (leaf 9664323600)) (.fork (leaf 13892714512) (.fork (leaf 116557896908816) (leaf 123154966773776)))))) (.fork (.fork (.fork (.fork (leaf 125353990062096) (leaf 131951059927056)) (.fork (leaf 138548129792016) (leaf 139647641436176))) (.fork (.fork (leaf 86871619387416) (leaf 94568200896536)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 102264782405656))))) (.fork (.fork (.fork (leaf 10201194520) (leaf 13892780056)) (.fork (leaf 116558433779736) (.fork (leaf 123155503644696) (leaf 125354526933016)))) (.fork (.fork (leaf 131951596797976) (leaf 138548666662936)) (.fork (leaf 139648178307096) (.fork (leaf 94568603549726) (leaf 95668115193886)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 98966650126366) (leaf 102265185058846)) (.fork (leaf 10603847710) (leaf 13892829214))) (.fork (.fork (leaf 116558836432926) (leaf 123155906297886)) (.fork (leaf 125354929586206) (.fork (leaf 131951999451166) (leaf 138549069316126))))) (.fork (.fork (.fork (leaf 139648580960286) (leaf 95669054717996)) (.fork (leaf 98967589650476) (leaf 102266124582956))) (.fork (.fork (leaf 11543371820) (leaf 13892943916)) (.fork (leaf 116559775957036) (.fork (leaf 123156845821996) (leaf 125355869110316)))))) (.fork (.fork (.fork (.fork (leaf 131952938975276) (leaf 138550008840236)) (.fork (leaf 139649520484396) (leaf 98967723868206))) (.fork (.fork (leaf 102266258800686) (leaf 11677589550)) (.fork (leaf 13892960302) (.fork (leaf 116559910174766) (leaf 123156980039726))))) (.fork (.fork (.fork (leaf 125356003328046) (leaf 131953073193006)) (.fork (leaf 138550143057966) (.fork (leaf 139649654702126) (leaf 102266661453876)))) (.fork (.fork (leaf 12080242740) (leaf 13893009460)) (.fork (leaf 116560312827956) (.fork (leaf 123157382692916) (leaf 125356405981236)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131953475846196) (leaf 138550545711156)) (.fork (leaf 139650057355316) (leaf 12482895930))) (.fork (.fork (leaf 13893058618) (leaf 116560715481146)) (.fork (leaf 123157785346106) (.fork (leaf 125356808634426) (leaf 131953878499386))))) (.fork (.fork (.fork (leaf 138550948364346) (leaf 139650460008506)) (.fork (leaf 14227767375) (.fork (leaf 14228774996) (leaf 15033172047)))) (.fork (.fork (leaf 15034081376) (leaf 15301640271)) (.fork (leaf 15302516836) (.fork (leaf 16107044943) (leaf 16107823216)))))) (.fork (.fork (.fork (.fork (leaf 16912449615) (leaf 16913129596)) (.fork (leaf 17046683727) (leaf 17047347326))) (.fork (.fork (leaf 123159530176596) (leaf 125358553464916)) (.fork (leaf 131955623329876) (.fork (leaf 138552693194836) (leaf 139652204838996))))) (.fork (.fork (.fork (leaf 125359358771296) (leaf 131956428636256)) (.fork (leaf 138553498501216) (.fork (leaf 139653010145376) (leaf 131956697071716)))) (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 138554572243056) (.fork (leaf 139654083887216) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [8, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 33] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 9, 33] (by decide))⟩,⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩⟩⟩,⟨⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩,⟨⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [1, 11, 35] (by decide))⟩,⟨(m.upC 3 0 [7, 11, 19] (by decide)),⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 7, 35] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.sepC 4 (by decide))⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩,⟨(m.lowC 5 0 [4, 7, 13, 21, 37] (by decide)),⟨(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 13, 37] (by decide)),⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 13, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 1 [1, 21, 37] (by decide)),(m.upC 5 1 [13, 21, 37] (by decide))⟩,⟨(m.sepC 6 (by decide)),⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(m.upC 7 0 [6, 23, 39] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [6, 5, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 7 1 [6, 3, 23] (by decide)),(m.upC 7 1 [6, 3, 39] (by decide))⟩,⟨(m.upC 7 1 [6, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 40] (by decide)),⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),⟨(m.sepC 9 (by decide)),(m.upC 9 0 [11, 1, 41] (by decide))⟩⟩⟩,⟨⟨(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)),(m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 13] (by decide)),⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [8, 13, 25] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 25] (by decide)),⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [13, 25, 41] (by decide)),⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 26] (by decide)),⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩,⟨⟨(m.sepC 11 (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 15, 27] (by decide))⟩,⟨(m.upC 11 1 [10, 3, 27] (by decide)),⟨(m.upC 11 1 [10, 27, 43] (by decide)),(m.upC 11 1 [9, 15, 27] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 1 [9, 3, 27] (by decide)),(m.upC 11 1 [9, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩,⟨⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩,⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),⟨(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [13, 14, 28] (by decide)),(m.upC 12 1 [13, 14, 44] (by decide))⟩,⟨(m.upC 12 1 [13, 8, 28] (by decide)),(m.upC 12 1 [13, 8, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.upC 13 1 [12, 15, 5] (by decide))⟩,⟨(m.upC 13 1 [12, 15, 29] (by decide)),(m.upC 13 1 [12, 15, 45] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [12, 9, 5] (by decide)),(m.upC 13 1 [12, 9, 29] (by decide))⟩,⟨(m.upC 13 1 [12, 9, 45] (by decide)),⟨(m.upC 13 1 [12, 5, 29] (by decide)),(m.upC 13 1 [12, 5, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 13 1 [12, 29, 45] (by decide)),(m.upC 13 1 [15, 9, 5] (by decide))⟩,⟨(m.upC 13 1 [15, 9, 29] (by decide)),⟨(m.upC 13 1 [15, 9, 45] (by decide)),(m.upC 13 1 [15, 5, 45] (by decide))⟩⟩⟩,⟨⟨(m.upC 13 1 [9, 5, 29] (by decide)),(m.upC 13 1 [9, 5, 45] (by decide))⟩,⟨(m.upC 13 1 [9, 29, 45] (by decide)),⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [15, 12, 30] (by decide)),(m.upC 14 1 [15, 10, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 30, 46] (by decide)),(m.upC 14 1 [12, 10, 6] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [12, 6, 30] (by decide))⟩,⟨(m.upC 14 1 [12, 6, 46] (by decide)),⟨(m.upC 14 1 [10, 6, 30] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 14 1 [6, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 47] (by decide)),⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 11] (by decide)),⟨(m.upC 15 1 [14, 13, 7] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 15 1 [13, 11, 7] (by decide)),(m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))⟩,⟨(m.upC 16 0 [20, 0, 48] (by decide)),(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 0, 48] (by decide)),⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 24, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [18, 0, 48] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [19, 1, 49] (by decide))⟩,⟨(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)),⟨(m.upC 17 1 [16, 19, 21] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 49] (by decide)),⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 49] (by decide)),⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)),(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 22] (by decide))⟩,⟨(m.upC 18 0 [19, 16, 50] (by decide)),(m.upC 18 0 [19, 22, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 26, 50] (by decide)),⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩,⟨(m.sepC 19 (by decide)),⟨(m.upC 19 0 [18, 17, 51] (by decide)),(m.upC 19 0 [18, 23, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 19 0 [18, 27, 3] (by decide)),(m.upC 19 0 [18, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.upC 19 1 [18, 17, 27] (by decide))⟩,⟨(m.upC 19 1 [18, 23, 27] (by decide)),(m.upC 19 1 [18, 27, 3] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 27, 51] (by decide)),(m.upC 19 1 [17, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩⟩⟩,⟨⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 28] (by decide)),⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 20 1 [21, 16, 52] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.upC 21 1 [20, 23, 17] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 5] (by decide)),(m.upC 21 1 [20, 23, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [20, 17, 5] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 53] (by decide)),⟨(m.upC 21 1 [20, 29, 53] (by decide)),(m.upC 21 1 [20, 5, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 21 1 [23, 17, 29] (by decide)),(m.upC 21 1 [23, 17, 5] (by decide))⟩,⟨(m.upC 21 1 [23, 17, 53] (by decide)),(m.upC 21 1 [17, 29, 5] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [17, 5, 53] (by decide)),(m.upC 21 1 [29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [20, 18, 6] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.upC 22 1 [20, 30, 6] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 19, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 7] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [19, 31, 7] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 7] (by decide)),⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))⟩⟩,⟨⟨(m.sepC 24 (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 28, 56] (by decide)),⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩,⟨(m.upC 25 1 [27, 29, 17] (by decide)),⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.upC 26 1 [27, 30, 18] (by decide))⟩,⟨(m.upC 26 1 [27, 30, 10] (by decide)),⟨(m.upC 26 1 [27, 30, 58] (by decide)),(m.upC 26 1 [27, 18, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 26 1 [24, 30, 18] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),⟨(m.sepC 27 (by decide)),(m.upC 27 0 [31, 19, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 0 [31, 19, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩,⟨(m.upC 27 0 [19, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 19] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 19, 11] (by decide)),⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 11, 59] (by decide)),⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩⟩⟩,⟨⟨(m.sepC 28 (by decide)),(m.upC 28 0 [29, 24, 12] (by decide))⟩,⟨(m.upC 28 0 [24, 20, 12] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.upC 28 1 [30, 20, 12] (by decide))⟩,⟨(m.upC 28 1 [30, 20, 60] (by decide)),⟨(m.upC 28 1 [24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩,⟨(m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)),⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.upC 29 1 [28, 25, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [28, 21, 13] (by decide))⟩,⟨(m.upC 29 1 [28, 21, 61] (by decide)),(m.upC 29 1 [28, 13, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [25, 21, 13] (by decide)),(m.upC 29 1 [25, 21, 61] (by decide))⟩,⟨(m.upC 29 1 [25, 13, 61] (by decide)),⟨(m.upC 29 1 [21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 28, 62] (by decide)),⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [22, 14, 62] (by decide)),⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 30 1 [28, 26, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 14, 62] (by decide)),⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.upC 31 0 [30, 29, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩,⟨(m.sepC 33 (by decide)),⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [35, 49, 1] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 41, 49] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 49, 1] (by decide)),⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩,⟨(m.upC 34 1 [38, 50] (by decide)),⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 3] (by decide)),⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩,⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),⟨(m.upC 36 0 [37, 44] (by decide)),(m.upC 36 0 [44, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [38, 52] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 33, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 45] (by decide)),⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩,⟨(m.sepC 38 (by decide)),⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩,⟨(m.sepC 39 (by decide)),⟨(m.upC 39 0 [35, 47, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 55, 7] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩,⟨⟨(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩,⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [45, 33, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 0 [46, 34, 10] (by decide)),⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 35] (by decide)),⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 59] (by decide)),⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩,⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 40, 36] (by decide)),⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [36, 60, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩,⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 41] (by decide))⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩,⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 13] (by decide)),⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 44, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 42, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.sepC 48 (by decide)),⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩,⟨(m.sepC 49 (by decide)),⟨(m.upC 49 0 [48, 53, 33] (by decide)),(m.upC 49 0 [51, 53, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [48, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.upC 50 1 [51, 58, 34] (by decide)),⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 1 [48, 34, 18] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩⟩,⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 59] (by decide)),⟨(m.upC 51 0 [50, 49, 19] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 35, 19] (by decide)),⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 19] (by decide)),⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [59, 35, 19] (by decide)),⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 0 [54, 36, 20] (by decide)),⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [48, 36, 20] (by decide)),⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 0 [52, 55, 61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 61] (by decide)),⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 61] (by decide)),⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 37, 21] (by decide)),⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [50, 62, 22] (by decide)),⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 54 0 [55, 52, 62, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 50] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 62, 22] (by decide)),⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.upC 55 1 [54, 53, 63] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 51, 63] (by decide)),(m.upC 55 1 [54, 63, 23] (by decide))⟩,⟨(m.upC 55 1 [53, 51, 63] (by decide)),⟨(m.upC 55 1 [53, 63, 39] (by decide)),(m.upC 55 1 [51, 63, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [51, 63, 23] (by decide)),(m.upC 55 1 [63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 48] (by decide)),⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 41] (by decide)),⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))⟩,⟨(m.sepC 58 (by decide)),⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 26] (by decide)),⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),⟨(m.upC 59 1 [57, 63, 51] (by decide)),(m.upC 59 1 [57, 63, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 59 1 [63, 51, 43] (by decide)),(m.upC 59 1 [63, 51, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 28] (by decide)),⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 52, 28] (by decide)),⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 61 (by decide)),(m.upC 61 0 [60, 53, 45] (by decide))⟩,⟨(m.upC 61 0 [53, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.upC 61 1 [60, 63, 45] (by decide)),⟨(m.upC 61 1 [63, 57, 53] (by decide)),(m.upC 61 1 [63, 57, 45] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),⟨(m.upC 62 1 [63, 60, 46] (by decide)),(m.upC 62 1 [63, 54, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 62 1 [63, 54, 30] (by decide)),(m.upC 62 1 [63, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 31] (by decide)),⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 1 [62, 61, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [62, 59, 55] (by decide)),(m.upC 63 1 [61, 59, 55] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)),⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)),(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide)),(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))⟩,⟨(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.conC 1 (by decide)),⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 0 4 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.bitC 1 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 5 0 (by decide)),(m.bitC 5 2 (by decide))⟩,⟨(m.bitC 6 0 (by decide)),⟨(m.bitC 7 2 (by decide)),(m.bitC 7 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 9 1 (by decide)),(m.bitC 9 3 (by decide))⟩,⟨(m.bitC 11 1 (by decide)),⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 11 5 (by decide)),(m.bitC 12 2 (by decide))⟩,⟨(m.bitC 12 3 (by decide)),(m.bitC 14 0 (by decide))⟩⟩,⟨⟨(m.bitC 14 3 (by decide)),(m.bitC 14 4 (by decide))⟩,⟨(m.bitC 14 5 (by decide)),⟨(m.bitC 16 1 (by decide)),(m.bitC 17 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩,⟨(m.bitC 20 1 (by decide)),(m.bitC 20 5 (by decide))⟩⟩,⟨⟨(m.bitC 22 0 (by decide)),(m.bitC 22 3 (by decide))⟩,⟨(m.bitC 28 0 (by decide)),⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 28 5 (by decide)),(m.bitC 29 0 (by decide))⟩,⟨(m.bitC 29 1 (by decide)),(m.bitC 29 5 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩,⟨(m.bitC 31 1 (by decide)),⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩,⟨(m.conC 11 (by decide)),⟨(m.bitC 33 1 (by decide)),(m.bitC 34 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 39 0 (by decide)),(m.bitC 39 2 (by decide))⟩⟩,⟨⟨(m.bitC 40 2 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 2 (by decide)),⟨(m.bitC 45 0 (by decide)),(m.bitC 45 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩,⟨(m.conC 4 (by decide)),(m.bitC 47 0 (by decide))⟩⟩,⟨⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩,⟨(m.bitC 47 3 (by decide)),⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 47 5 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩⟩,⟨⟨(m.bitC 50 3 (by decide)),(m.bitC 50 5 (by decide))⟩,⟨(m.bitC 53 0 (by decide)),⟨(m.bitC 53 2 (by decide)),(m.bitC 53 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩,⟨(m.conC 3 (by decide)),⟨(m.bitC 54 4 (by decide)),(m.conC 9 (by decide))⟩⟩⟩,⟨⟨(m.bitC 56 0 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 59 0 (by decide)),⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩,⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 61 0 (by decide)),⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 4 (by decide)),⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 2 (by decide)),⟨(m.bitC 62 3 (by decide)),(m.bitC 62 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩,⟨(m.pairC 2 1 4 1 (by decide)),⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩,⟨(m.pairC 2 0 14 0 (by decide)),⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 21 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),⟨(m.pairC 2 0 25 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 28 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩,⟨(m.pairC 2 0 38 1 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩,⟨(m.pairC 2 1 41 0 (by decide)),⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩,⟨(m.pairC 2 0 62 0 (by decide)),⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩,⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩,⟨(m.pairC 4 1 21 0 (by decide)),⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 25 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩,⟨(m.pairC 4 0 28 0 (by decide)),⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 38 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩,⟨(m.pairC 4 0 41 0 (by decide)),⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩,⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩,⟨(m.pairC 4 1 61 0 (by decide)),⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩,⟨(m.pairC 7 0 21 0 (by decide)),⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 28 0 (by decide)),(m.pairC 7 0 38 0 (by decide))⟩,⟨(m.pairC 7 0 38 1 (by decide)),⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩,⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩,⟨(m.pairC 11 0 62 0 (by decide)),⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 14 0 25 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩,⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩,⟨(m.pairC 14 0 49 0 (by decide)),⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩,⟨(m.pairC 21 0 25 0 (by decide)),(m.pairC 21 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 38 1 (by decide))⟩,⟨(m.pairC 21 0 41 0 (by decide)),⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩,⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩,⟨(m.pairC 22 0 38 1 (by decide)),⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩,⟨(m.pairC 22 0 61 0 (by decide)),⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 25 0 28 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 25 0 38 0 (by decide)),(m.pairC 25 0 38 1 (by decide))⟩,⟨(m.pairC 25 0 41 0 (by decide)),⟨(m.pairC 25 0 47 0 (by decide)),(m.pairC 25 0 49 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 25 0 55 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩,⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 28 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 38 1 (by decide)),(m.pairC 28 0 41 0 (by decide))⟩,⟨(m.pairC 28 0 47 0 (by decide)),⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩,⟨(m.pairC 38 0 41 0 (by decide)),⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩,⟨(m.pairC 38 1 49 0 (by decide)),⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 1 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩,⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩,⟨(m.pairC 41 0 55 0 (by decide)),⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩,⟨(m.pairC 47 0 61 0 (by decide)),⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 61 0 (by decide)),⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,9395474433,9395867650,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,151735020720141,81369497767950,151738241945615,310099059052560,327691245096977,362875617185810,433244361363475,327692318838804,362876690927637,433245435105302,362878838411287,433247582588952,433251877556249,50583172648987,59379265671196,59379802542109,332092513292318,340888606314527,393665164447776,464033908625441,340889143185442,464034445496355,393666775060516,464035519238181,217714846175270,367281180872743,376077273894952,499222576205865,376077810765866,393669996810283,499223113076780,499224186818605,27649085486,55572729904,57720213553,62015180850,53959954483,57720410164,62015377461,62015639606,57718050871,62013018168,160547220000826,230919187501115,230921334984764,459649822396477,477242008440894,512426380529727,442056560644160,477244156055617,459649820430402,512430675628099,477242006474820,512426378563653,24430153798,28725579847,398961164933269543421546569,55572861002,58794086475,63089053772,55033827405,63089119310,63089512527,63086891088,34536232497912903700562,239715280654419,204529834561620,239714206650453,239718501879894,459650896138327,486040249208920,459650894303321,486039175204954,521223547293787,450852653797468,521227842523229,486039173369950,521223545458783,21745864801,25503961187,29798928485,21206896743,56109797481,59867893867,64162861165,55570829423,408630210234900743977504880,32174977212080062009457,208931102888050,208930563919987,477245766996084,490440443531381,543217001664630,477245765030007,490439906529400,472846644777081,490439904563322,543216462696571,208932176760956,204533591281789,490441517404286,486042933760127,486042931925120,490440980271233,490440978436226,481642737930371,552013629591684,34536448719079703908485,244119770468486,244119231500423,543221297156232,512434432610441,525628574109834,508035312357515,543222907768972,525628572143757,543220758188174,244120844341391,239722258862224,244120305373329,521231601340562,521231599505555,525629647851668,525629646016661,516831405510806,552017925083287,31947657368,33021399193,31410196634,31409672347,31408623772,33021464733,31947067550,31946543263,31945494688,33020809377,33020285090,33019236515,26577834148,26576785573,3664450022650534889795930886310,66311590055,67385331880,65774129321,65773605034,65772556459,67385397420,66310475949,66309427374,67384742063,67384217776,67383169201,60941766834,60940718259,56645750964,302267762492004626020765877,274910391472310,266113224183991,266113223659704,274909317206201,274909316681914,257312835670203,556419732115644,547622564827325,547622564303038,547622563254463,556418657849536,556418657325249,556418656276674,538822176313539,538822175264964,538817880297669,279308438048966,266113761120455,266113760596168,279307900653769,279307900129482,547623101239499,547623100190924,560817240772813,560817239724238,543220758712527,543216463745232,279309511921873,274910926442706,279308974526675,279308972953812,270504289997013,560818852565206,556420268658903,556420268134616,556420267086041,560818315170010,560818314645723,560818313597148,552017925607645,552013630640350,218839483159155665702949089,4107749085576597731,30507002302834934255472677865918692,379611858025047785011482854,2317670402008590994683928187113,3723878398533908715133967536363,290175845748689986590642412,35421892403824187412719,295012731564574974149791985,2505885644570463920013420826867,2525699939344351588941450088693,25962752021863400147132925538177270,218841106616742743149580537,2476109802223759511185823535356,27451673835331179581695,394127675786517427570020610,295005647204103767823323397,30506011840789485172599468301488390,25962752021863695240977312612389127,311907879299243541086212361,23909610725211147211018,2416152844,4026765582,10469216527,36780085521,38390698259,40538181909,44833149207,3490025753,4026896667,7248122141,11543089439,37853958433,38390829347,41612054821,45907022119,129756063437096,129756062912809,402469848453418,411265941475627,398071264547116,398071264022829,411266478346542,402469311058223,402469310533936,411265404080433,411265403556146,391706724463775440139620659,391706724319651455163306292,31289353326164871090485,33650536567599693697334,33650680682787769553207,394124871286943072905269560,33945864629959086248249,472847183614266,481643276636475,468448598135100,481643813507389,472846644646206,481642737668415,226526510551360,235322603573569,222127925072194,508035851194691,516831944216900,503637265715525,516832481087814,516831405248839,25962752060549764190503219527389513,2525699939344351588937154597195,25962752060549764262585005237047629,2357267556681259372349974155598,2337514919485463383937099796817,2476167837747515523381427867987,2525699946428766109927489311060,110874169685,86178107734,2476177510334501902959153615191,379620269776376397173166425,257527913381994995692802395,276870726549865660946780509,111947911519,110876397920,3783414369405650210799482769761,461828554846805744978694499,461828554846755158853521765,473913975381508598435877222,2476177510334555939557612818791,2525699944067294602927847412073,2060145022143449308805405741419,116243075436,301056917940763964056211822,291385511383846930658562416,228513546299462681098326386,295010370147117758516138356,2387033736919700929549111398773,278084965896596592349352311,33650536567599694778744,291386101679666085457367418,102823137660,102286266749,113023684990,2436495720376259463441191375231,297423793991242605182685568,308311653576219430940381570,28042366043830084112772,229723062631056051436032389,30550979072081988686216,102284431753,3773395991840173693419877044618,696981374102783336584288512231770890441099,30551231273664879989134,110337495439,696979375635865440794415236090395668844945,478750269027835068952154514,484784271504135513069195668,102285480342,112486027671,308304126367774272855937434,2525627403204806843238224007579,27747218134252147839389,3783299521305122794240196153758,8600633083084024076584563507335587,2466236504464184582819367489959,24501764877506079494713451443851688,470287788290532664729211306,105505984939,470277161668759962972721580,67797605706495997883648211980384342448,301055294375075096216506803,105505788344,3723877189608053071708579172794,70456386216624327301416111297609929147,461828407236833154376339900,3763492480381354750471275680189,111948763584,301056475002715806500065731,25475914823453546451572389402186180,111950074309,3525797111177821447951515521478,37634727005355653272007,301050276302176920407773640,114095002057,102820712907,284125610047548079492993485,295012731672674566863458766,3723878399419406515654096589263,1881880445346907620353327534544,3179184781248341435960600039890,46773449806549502104435078530350984275945695023573,2079960525695456527984223687126,2109671086638305654581802668503,302259054529800367040696794,297430878405763610013012443,2466237713242430244858865783260,2436495720376259463441191571933,2466273982050450724810612576734,36749283289814641971681,302259202175839138057359843,308303240906033336071000548,308303093296051949375623653,37634654943360616010214,114094805479,23762234693481031799276,696981374102783336584288512231770889916910,207959003208440487017452016,302266581756288516842918385,304684728327017044555895283,37488324078818037895672,37192671561571062813178,3733781915305984538622387294715,691534197451538212190534726467527252087294,275661653282447617422365183]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 47858559656397432925936489246078613929871293169795900819206803319310306355524124290485223718844403283964958791223627661222920498883307092867311419316709571307099883703564993570830755075141704168838104707065018322235829504025894908147039206763628348051702273855794363200005991289593681217047356434486149871690451467848697125447081818115820493192725699623233691366260542356846593064429491861075760415490828939283731197124824596402240633597708767083050874829048306724105413088972438051241618592777074160736882530980317453479612396813503355442997709237235999518937312235939245833746959290847056539712323641586231630585852863990888366543177529916802192874579889567294019785057801872292036561107649688450087054514173460349991210683662722020581430752234802132945345621637599182787401732037415067348102914441286926390670478529676232317120761659936352957585294718497895980527608627569938426055976003611417409702901673048265423390593314670753957962230197867702963242334558024855372150185392542436609793648063066985989636513135709122839703577834465887878606559026012209957377325419027329806733320758984623927264316593422177479822738293313482894469250635063801057122103924797041257761095771174922031552167753865958174471419385761967157618819193167299506119313485928712835320851324821714996311800522538707573667333970548591355674092127613536764443424262726144931436254664555302587758445771950963245482675473148339103766013300344798251425433831493710300152448032484846995817423962648253220080011928432933090180963442744204923821333199125623689935987898058729308232154520333560040498208758986287762948078400926513164849544504700360000568211848495683086415817807701974313168272961435188925106149000269506376963759673699397460953586617133446063877160053058311849318972878155342548956251247026730080741358681117784290288325791013275292868421731847834398672822000942109050176874435309767070333593862790443051242576585626419656393193485574730141032687932298296108761031634906792002626545152963332990997908119011289081800464961646755452037458240817617430012740152471653204877061924707238404988319826623210529763636420590186767135221511329584648396383313418507778285665258530403323001557349716736148363084721771781399210668717774229789099688674621487997987862562517729904648249255050598679105652735140518118730507149539457801990884441395509007037003930421573956363712756035214838612167457805068781731185436737964405422540119701101653902519021942359827242752213134295136084722182720824661637455510110697367346897666209625039822986639165190210459144206087300173363083416549222886984434098861495028220290361108495200807757566246114038827674062001179952250888119262729340921963887838891525565148640540806540410107538458819840954144966440507919132551994654787166307035235724217606676006871894824797424680239666698099909084238884647537782351972013739335500650478949414974320808170911820077516727008178197706274654393578615229196271191903376931201737581952541186805010783843960599238640055257797811730857319343722200803991267379770535921557297219277367592134115934069341305933225824482654544460377324022167028831481029396798607280021863832653298174548586963117680178607801554089626732712980642385521028441088660954793975245857990198923548609890919486889443335667412515141659590189652842763232405381190515818972759630369195927986049961565409917370630570238759516782557912547120021188449479308710895393627362389052534652823222390874524703246751168904756269582012247015257531308548899837975891252420571956544186976719163564218521724390683081923146281293842706915428832584209181694329849008450829974380667281449874080054521720967724754957584619269401671886676440938170393060129801771550358192306044739186331354417656658812280671077410306518847058294224292868543171531502542129591428255695691826642952073760314452027619233212905181667618166707174294495779317648964784165556007050772614198010695494991138867778111903149025616546643950994251800052613508097504145198279033037765076827766644638659578668436333646998673582112658455165647621175303245741693321049681212148162402130628117474133376262217268954948965005148065526520546085983920505547395775635863400786563986556112999292709292556260551412239497085838333919664876258185070470738294148128498550108171199829900904365780546865236191716174544451347830360696793976776279771468027846078430657630437276879812411350760416279532926926850)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [33650104160455031427584,308312391481982579375968770,301058836456188620449812996,3773395991840173693417729036812,70456386216624323759461067773664432656,3729382946277003796,115170382360,2436495720376259463445487063577,461828554846790351815905819,37635916008439206875679,30992789678531565930422283925426720,3783298311641415349487571767841,479948568225676996370371107,101210690098,30551104963943676744244,479958604479581744309408310,70457359891139638563532955323616924217,110873776698,115168023099,3733781910583005487027845075516,2832560357779561272978568680000,308312981777792938081489473,302259497341767518455140932,24502240263406274219370601326875205,2416735828444972180940004954694,295005647204108173386584647,37635771961429442105930,253228318989209752806616308309103350355,2436488466673677722497690833492,691534197451419366315262964140858274222679,195868859424670205243167320,303466651661380148934578777,3723877189608053071699988222554,276871759909884336914338398,3723878398533908723922275439200,3723878398533908688737902826082,116242879075,30586745259800272914017127693324915,3733780710070000138483015848564,1862074615562820714623477650037,3763492480676610742045980365430,2416716485631858351272060949112,2436495720376259463445486867065,30506011840789780536692826153063036,37635645825446913348222,25962752021863695313052498836361855,250275687008068527623017092,158197280390965633489183690234156028549,102821302919,696982703330828645146361929322973008728715,36749283285420354081427,31289353326164871647892,167499523017566987426905964878648447646,3763492480381300654491941311226,229723062631082441593033497,3723985993964926174641589588767,93912720993800164919254990974959465830055331369767,4169507788863406813614371509033,113021063978,86177518379,2386998669363005811079865733956,30551104963943677268810,36749337333016075899725,3109852885197285618142229107534,257527913670278155382723409,257528208872226530263995218,295010370093037178250171307,257527470516024240295744437,6302376021042880159753819603245415347738244597428251825079,2079965361398698948907810526136,51629064364383274268703294845005451353241929614183195596854260,3464767858876643596773109628401493378334659400474711399648177333507071]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 130011032010675506061664620988674316029372189884059242996939186118065593658600440521685686906007375238217963041131745885887603782629666327895796539211574869004099700620518206722773830449310014920542858680408251727248868485395501077936828724960047760278191784631581778786807863263121929556883924081998063234242044030811209679072827233979470791787379995708589624424559434924510417613165133821292324644494244955201980840380786358399759398614243877438785133057427015747296896092072436234231948901540166049879052891502527743461365157104077618683048511076911359324384451465333316454692370873979460445921042951542508449906768505745546898042129166975695132901954636976302178514946798950643204004018327308237718724221917027196334620912960558516452747137934020165920599295856100687323346062959237763184308144485538909317254179570115377645505240165517078691134493113788630061244709204517413263767234197293841323267065852286615999170544356600651418925003165247576654125791908056231468379041070414014567065176228108772971996653821107497784027203753321053208212827257161920842796842982926302222886513429394035363191493011998545565531588190381298153593999838554627975803448700895256090459137249272180073209018747894951289758273019616592979792939253669923415072538023709888565496195691803549277820151397849296508275704423621310546813142449365624260718864712563545946375339594060563994556642977495504619862493571708955857576647058064437213172152963829523663384034883094208723666386482683805507390455956060094354961921605318878690205687502701164821108688853873499619550422492571939797996351190671615580114833618964550307860159282638142453799934861117687519767082426971253276942258434478508886735065509213652015242739552693192562659807420549615491706448649936044727504266158436362750286829857140088733447371406764597532890441370983848342737388069395153355057390449394509446102127602615859835050697197186206254358315725554848391775060486627752491243584946789587918765555064649997070350078042582972241984999549263060015938706054674178670170129126011928587658444889165371529126877464982959687781338587814614835325465044044802120156670403030088574347558993303310019291013923886061724612379401407742257353842476343101075085412223984175960327516844035424659717742713080708323563381292086189588900415841238335506671055284151016986486428839071099268073903646707215084256294249437930823638119757141581185417811984442043526075812805710470485970725895963389890569027803929852486710061608662860698321616399701479098861540772252340473716233970018807886480129070958727462559738651311508461328752430489474533000404958761501345587865279574895852837814736650323055695516379121970846707157460422190696476107731128636967284286149180641265788002806736688056033426286435107242608941420618789810726769485299976445835933848482615383032142506899413874035982877251338128394918373534811891574667542475839083536701161645132306245808538172406603440441419877076740615304642057916436519725173937461309176476090123075565601229835224373062873881153373325012745288960648908962008516202014956036447943108137891896768363724402935424521861808435791630988589239689692179514541253462267792305)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [33650104151658132509856,2476177510334501825987165656225,305885979580639835958940834,305885979562621034839184547,114094019752,305894981663805400258057385,113020540074,110873253070,25962752060549764298607203038303439,295005647186089369313842408,20528274693986792055417305246897389,302259497341767517918794990,2476107384224474260752938898700,305885979634683029876970766,302259202175810550217938192,25962752021863695240977312612128017,28558900526089675536221329599468818,30506011840789780320504639868671251,2416716485041508486718147040532,37339633152170875229462,696967412583903376551116235834102146798872,3723878399419406482655862363417,2436488466673677744486849549595,3733781910583041515824864040287,4288379048182891878979671692641,2416686261748444168401519416763,116241765820,696982703249649478249851455875727225787837,30506011840787714231125196656088544,3179184781248341394178352879087,3169321156518168462776132703728,105504740849,305895129976429694563030515,93911472059502274191776530277221610835750851745268,28383297448057268208642854738441548702088771578384290818076743762546300407,34831632655246777521657,111949288954,2466271563903663596975080740347,276877368242553078756578815]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1825443319446513925082839963791219985891164630990458843201075859833900100803240286602948046975376439141073788050180183783035924354325144645400901362248600852479694022754104729616634027510562774066981684461967103818091089584779031502808400515924284939304810076309386939726812632492530745512389519238487362344661411072506859333273120685715253188953285870343776074752413619795720389100178145846696688338675365287222487863249901457153430178455710783433009714801471697949065198976308812477238898040066551190025106522996456992997696377607039261678515175150231851694357963100483286964663321418080623542494943590903787924151097500471038843192659916315753232054807623116893883243680186534509517272295739930407146551431939846623327478571939323219823803336331667873758517861010837031514322651591167308051865564653024110023382337268262921051631848844510239260123607471180826534923709752336142308216837378011326244892357984305302266435079057597878913767138023568861785478295684275774398752611411886947546161314218058995638069680184470561331960687596665369261908390960473648749680741614879854323251476083056602041110782692039111329606206887590139741105962503388592532671542398315146294855744087751209242206491316164233427046127082832561884169792291980033072931663440333879276722711949844879383332538925280327607717087749367719188018671320561349757052892760944084113861601712955560914593192509867843066787252356480746493422698540773318738117557746360553449553041906739644806321191252360192549214623917153356601417525568426543247700677826299364108041302771978795742647126938668822550073297356555523848742522426747048547231551358960775909403601213063416868364170928208918317971720583934025450228692439689477584925221831209821610102442159043782221805613648486762300428488991384991384449281889867991651985824673931689539554094615107980143808397428411836405866057331241729601278390876831568738624769713171655390263305891992487055069594349958365683358320986021729254050464706276167162714294866572399796068192043525432348676076234591301721875034818883121446388325291620866996902270651652254456286091394019717524463598485164168426269488976537100263039859591509432227421709734104384141875861516754854287577810979270166659070133394257201097391468297346117046694383930190636002569074582285719554774890048455418277819909932252943518404633566948295001018710169128350447673738588490915412186662100984823229238573029322255893751164609074670424352925771343617485261437919273279358305245195734707271353531581947567316388720881741223026390135472895124184561048806388716137903938325940897648280455950709130481879296195696426963524064083701564507413314580439149818302032174315212662077164240279387438279740039598654394733412094067210011189674147956546700361061523969935117803265707098978214955585248740392750548462125070520183721722988207877402949646157883481414625813100150552805398036523832103607854097117497903536619012389374591135455082907157724494078544125)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [696981374102783355927101626065837685216773,83086648750900355681845256572353123847,2347400303698572666690706478601,691534197289090753966468613826046449030673,84415795448678549124482310457865508371,3723878399124258614864468776470,70456386216624325530816945786311743002,9317956058027188911068416241286539404453251273538647954974,32470161148251430589984,25962752021863695096846731642181153,84415795448678549124518348053125010980,454574999821002989960435239,379620269776376397172643368,3783299521304906568672933287465,10304662526724178028491843487176235,85080896402689045516077917554661627441,304674690433802035743036978,116241962547,101209577012,16771543419802633422976904548427954256939882048,696981374021574484519590694426090201552452,2436495720376259463439580763717,19959772940113096557003625862895175,23909826915584906827337,37487134778853996598861,33649779844097590302287,35420667275173707650641,20284846164662158320711406885869140,23909718829193849738838,2476109802223759500190170060375,305885979580635431469422171,696981373615926245292694270235690526578271,34684040540910610683489,33059484033738884519523,1361288325845743537990507529104133618472553,4540129834176255595,23909772878986988361324,32321614270791040505454,3783299521305050712447506159215,83086648750900355681845256565642008177,2416686261896018120985289528946,37191554706249824999028,34240472037204135482998,3793203037191682791817545258617,3773395996563116707419159271034,32026394321216353146492,37486702611429177890430,295010370147117757173962367,696978715322085048629981204411226082252417,30506011840789780320504635842139778,30506011840789780536690616122513027,1792733046039803231030173505156,33060384698677232178822,2416724951802412891149093475977,5709671416650001142840272022768066078206072458,422944692818431650386781456430458263379166937969509104758853768843,51629113404246428964977887947714346995575228301154464493246093,51629113404246429143383849535959332127860974482341356541089422,422945697399953500875852310867831666701468339279630161928449726095,422945697375418606445231820688215708534376377603609059224272017040,422942885233841153212249622254554111499821963748369939336810239633,51628524925955447460551418251951157603593160242716827530335890,51628770125240159304171615673674191714499132319332832204068499,51628377803391831108025523136012413703723248328345896600508052,422943085953962145693443995251205564606038603676247633998504040085,422944692892006404683719537213297905768641125879241416791339341462,51629113404246429143503634912669724459486677453683835341674135,51628377761482540282322350946123942935988670602803702282884760,422940876193436009812777300712949352282109612760347107791375472281,422945496459093280824274188880364949293828969854427780224324998814,422943085953947176261942351679365083360278785707152160606584608417,422944692818431650387718136746737674630007741637380081056392451747,3763492480381408751883483223717,32174472690159508330151,34535655966782998517416,33945143970446965806761,34535439789602838222506,27451890065298370401963,34535655962384952006316,29517817271173190391469,31583672463447323907758,29517817253581004347055,31436639013189729228464,308303831273912288226481843,302259202175839138057459380,406215605132538870822868661,360275537912893099765470902,340930363831955191593768631,340930363327552033328273080,442483380261475680100226745,442485446314837330269509306,442485446314837330271344315,423142632894712303955416764,423138205676134613663028925,308303831273901293110204094,308308554216915279507527359,308303831273901288814712512,305885389230775280165754561,324003336069812545592399554,257528946796054668970464963,295005647186089374683272900,253902021276796855387788997,297422908529495076428682950,308303240906033340366493383,297423793973223807016081097,3783298311641415378067088447178,8600633083084024328786146398639820,30911660032861337989466484223645389,35049271596843900279592537636476622,84415795567524424396280674722102875855,493257378863210619048629970,4278463445251997265129083442899,4090301396164705704361229620949,4209138803052015969734732486359,115168220888,4129886453165805148516367046362,4169464264581917168233097631452,104430278365,105504216798,105504937695,105505527520,475123491568991181428037346,479956833592163865285170916,484794898125908214825686758,489619974782594029768021736,489630601404366731524511466,109800494827,51628623005671524557481645677324292014425974250113378314131180,51628623005671524557481645677324212786263459985775784770180845,51628623005671524557481645677324074136979060023184996068267758,51628623005671524557481645677811089651954242906372510730983151,51628623005671524557481645677323955283848020040170454772979440,51628623005671524557481645677324153365141574287522589612218097,51628623005671524557481645677324173172182202853606987998205682,51628623005671524557481645678460126759271096359938822772135667,51628623005671524557481645677323955283848020040170454772848372,51628623005671524557481645677324093944019688589269394454255349,51628623005671524557481645677323955283850086309711483858360054,422941679662461129174889641399939200405626195189974551138560939767,422941679760558807838217048019499608286935037692186659488628250360,422941679662461132098428182953152134364563580819234052651068200697,422945697252789027237031233327131775849399508501749245934996592378,422941679662461129174889641388639707756155020383430141470258501371,422941679662461129174889657739474338591704562860130939219893065468,51628623005671524557481645679190293505002556495200923818432253,51628623005671524557481645677323955283852595066905508357379838,51628770155177194092291141954769308931313062232239795764238079,422945295518277962489462347836608690538941837322434715838401779456,51628623005671524557481645678541256397685703041634611777279745,422941679662461129174889641388640356793262337236883707782299916034,30255578934535570724611,34682797512225863112452,4863988760683452167,6302292200999905424022188292642395097316898944182167836426,6302292200999905336909236692198956602869685492862298658573,6302292200999905424021522623959203249493584995394960791312,290160055173617910392592145,32470161148247404025619,37339633152164432025365,3464764571283032544922138511585367172637625984013831799816281298081561,1198451700629332496592531134237,295012731564574964215748384,422939670205163317113745773076913672714127260636575020550349690660,166173459780896683451945461498086233894,291385954105665107338073895,51628524925955447460551418252762681768706455569645299020633899,2505892906980809614469024880428,285340734711818994744170285,422939670695588831877388174948704617679353702338965931602197387055,388084079742198385351595824,302264220284781501363099441,2476148492572930182314990343988,2416735833167861145145346496309,1904774467147267803964112144543202772592966485819271265303385816531367804422887225,2525695107773648276458404779834,4576066273292425020,2476144861072528324441068771134,422941679662419220615216170296805193879976407499090819230417065791,308312981777792936201656128,30831778316589461103425851427264323,256319725251937743998359365,270825064199759061132023623,3464731658781135712546623407392801772059838638511984137473813713819464,2525699944067294602927847085898,249913038346299138246847887147439757133,460619628919076135833966414,696981374102832883205835612903788915726161,302267467019820483630143315,302267467019816075650635605,1377629194593401295419422526826369738512217,2545499734240176183113789085531,35569592490168375711581,28383162636802588093784072798190119719570065626350562932968269053397604191,2476164203885642158507327035232,2179039251643550627919248627553,51628377710591225144408563770930445997593364780082215127390053,51629138004990642286443658201293458677993416198953979553814375,2476109802223759500195002423144,308312391481982578569746281,2773168248785530329362929948522,2476167837747515523384649095019,51629088965133334265789757954759945114761998846562602138769261,2337456890013122228009368131439,2436525944407211570107343935344,3733781919438559667073521162097,162184964348604980624268238839980660595,264782796933714012697237365,34978161647371867461494,2060145019929785945975989376887,2436488466673677744489534297976,2179001772729533281170834888569,411048357058066173695498108,270826835087190140470204286,290175256011325970941253504,696981374102783355927101626065837685741441,308312391481967185406957442,5709671416650001142840272022768066078205319044,3486308759976618446889656784773,16950613574683404086865992612748328347095570310,27585226001110549700297291700279180,34388838702500582397837,2047364697973484414159784232609026472023951,2337483489923144791385045079952,443691420259010822885676945,1743228743095269751715900168082,422945697252789028333558874738882515718710775967869181184053647252,3723878398533656513547049146261,422941679662470113757141813430610723627364516544301178871155562390,2436545287220307378776486647704,279289906678997778231400346,51628377803392927234253521313201066467347785540610638549915547,422939670205163319305998229073268212387880949650062909555508287390,51628377710592687136760304985595968730324610388837515576776609,6302292200999905456703252410899290483009237767573736822692,163513705180270131314024230653755332517,17769470778161000238398614088030119,297423793973217209137469352,2079965362136568718453262358441,34535493832798366832554,36306615475246240864172,10304672454428764718536550725425069,2179001772729479231376626063278,299847992103104139846981551,14006065903568963459179281589600965358947473329,305890702469599640033040306,2337458098201018016701543389107,307100218566825491315857334,304674986644565520563869623,3169340504202357646005953632185,357857391305911442713319356,9612937585880030404177053209725538007038655396531092527043,2052667653387236356515124800078343146805194,3464738239794930574138312534695393129298527785338131248165269257099211,3464767862292122634476839524712057615477042262651913407598708072421325,287759176754973586400647118,4107742508908419023,51628377803391830126743717124397243966428014710810578047506384,422939670744652637717238028570626794996341808925431400240545830865,28383378321314447913200459798020712343958277475708404661482830023848400850,696982703249649489134464017534816590239699,696982703249649489134168797521465664575445,37045314008291889780695,2238421686427551918456736683992,295012731672674566862411737,19554580314809042693171859540842462,2337507670653596706381431478240,232515751690299296517953490306326919709580735034132545297000544162141217003489,1388516896887678726222996641882120607733733,303472260534549017392715751,275662537807290264305571816,1350403942564537833399225782042702287706089,307094757591989314265683947,259945322155253498645157868,593522905270057345984512122461195089156083,604413935096909969432821738572785043838966,302259054529806964110563319,1361255759516408360197053730528824851634169,28383000850790494290114348420658064577330917622759964207827511232095885306,3464721778320796000448819058479100107291599675298941401988083421059069,27452052210267646138367]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 2776003590032045123042478848876379037031391579102709243667258472359711922647528057476142622537863450818389417811933868807515954869673260685680420743978058793001024777491180266291801465308977367377492764785117011833185402889539162089316560669862907845261271374458359639254346920976464525249632458950991418302464352907068698579881089575856075373845578221298025311392166559849891148793811790289049541471123846464883136050781280521397582656555504319458090816760596120875275187759839362323262343724873603677419783721935412598013595839799722639171082538717036058559641220813735438566281135209015786211880394145570065604146735941093082065373979124268969734420973753188763946479215907329906291695959591269254565748726454377721889570035762811308359904682587424975282337783104488369142183619827018248250117027548266116647233784881633470424425090004109668426371829764489975894595124120906707349536007663296924591800657667859013686933358664163681605825723248748084721292504107618145003882631992209421489759958704975936815823054211998036688504241654780688118591619880762625819498169908401266443738837187171524228101731232332544034975340173434731713719094785757139320377036674743495115028776870805028253284474325646690984951030511066400170538464893565259266788745149557232646434071859011812313414356558373418900296935705191861220085747148723322775452910071129251854990335388662803458772600049399849383782610071259783813040250514488048580065885256325178576777065596382456838637373616102380906661261574487033685351666580741315202511390351711529339842903237844725662681315220845275372054399866578608535614676445145322150930832402782245697595122747927127634736104639244738093750531860772232694163687825870792152005945560177820884700628558574749752081468955581564371350470477072099038745999956514242456188203669112601973615959308769219023611673142731054662563708332597165610287893851674258783837159611188653144919589865175551477093232713645381630273902904471569868226424441929475171628276167625983557688488710547782984016675570189074762962673837478916981198724313992002627144576909533477205775979093139483702164850473897447135651063054265058914180933459100180715340498845024184664055239225374972717431556088889466803612509951810334239428989937157146423016887186088087481604475922851668863570874527412207921104530822607450964711716485617957976620232382230877728209021809410733371327425446983471294373725456576873786783147339030258894964506261987931330013635118492108873654533451071883198145731102697093464380906266431212279517383097256222235373694839708405968261005928193987131409452570327437660962380530659016785878454025762331747189903302237704554507180851598838174210379195735950323086488163392010746972831728990192074833643876438248141317893593422334201596292704242404958360836233533181021462577056666150276660365827958625669886647006249374342746775213374755300322137604739815742888273665853611381975585514458141504302511665600861502234689803171390147784632003998897021513887878268592582563129987691088862932153724260840279055162296093119619815742491914563450463659297971619547820421252117362631444147946280434927293081600204843162595384482680230267704692421124252125418402026163948751703448133858136661425511169917307364908969052275912540018975482538980054938720024098409048918307786377684168303126701128368900978657025556529950892074973526267506940120459258109861700246010431306541929910559798015862303365729968886962362146606379394284026417912308741043281127261075175749076622866052272490682816251405790448290853585428180898308103171566792363350264231461109060079822635848719007146114281069842174814229936589445873669179344115752445960269483126041503202218254475110732309807948763169864300614274311894673238036363753031514517274617319553053258329263996594956120897998160998676325686952826552186183423923526980468962926117426233200755893561626433533470100377921455322066228540747849444163862959579020178732199714783472011026424419527778438798997438276166467284920861485762382310975167432363190)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2387033729982698209565729757184,51628623005666408766484086140803059162925027926829008420116481,6302361055265801680875157768917503484298428167577348118531,27451889966313866500101,34831632655242214119431,275662537915365662125955080,25962752096817538851017280992876554,3179184781248089192591434487819,232514205618219670661232729021890266963653242585144223686556900237543254300684,422939670842744324954246412452423412621317745223289916936447891469,35126023839124121131024,691536856150918650112532729344155108448295,302259054529800367040796716,2218613433034261641730739705901,249913362330033684449547792764007028790,286547741313379242513242168,1904776276067405285494823919787428246914222616819848826563231175378676304881948730,34978918342278345529404,2476109802076023400422259464255,696981374102832883206426034821534257518656,3109856503562993133419739551809,308303683537808117436684354,308303683537812519241291843,28042438110221288937541,27156489905753658497096,1361287663909043520254777381361671472126026,2337443590648406740186889230411,227305653569578170133059660,227305653569584767202826317,232516414406249688850386736904096773240186642869560355427036769308580076886097,51628696580425455763292154674920175428205047602768620901668946,1862070986719092325309359888468,31879811277092125317206,51628377803390368625106386221479079895676555559959718886938711,232514868293736730234502687092100647058005017140935552464064015460825252010072,37192905966481298561114,2357323175976059072650696005727,264782796933714014039349345,19959772940112653781115855713048674,259947093583189105867266148,232515751690299297924097880723079919025647237226004560986008602774847633004645,3836152894397205858900489783390719197829011558,461828554846816746537982056,19311171596153290128352630305921131,232514426474104413463831248147062861275047653308019448958716936134016063805550,301058541308287839143499888,307098446706524521676904563,307090477604956506113710197,301050571432054504695732343,51629113404246429277308106103853463308700987089574004377557112,28383405259865537566214788177148810487800959087160812774133335349722912891,34093618750726335109245,305895130084535885419649152,51628377710591225501220486947420416262164857142455999223076993,20852842772501821809555395412170882,422945496802402215724553552943461679648552235417792458624312055939,2436487257009826217531498338437,167500902667128020416826783050263828616,4143813095423580297,25962752060549764298589608973473930,273244834714925284021344395,51628377803391830974221051944828674854508938692455727564626060,15603949493767832455890571841894520200170403876779380192806528109936408769631630956686,168167626213903181131345639724951935121,3773395991840137655824617052306,37634727000958949562516,3423140386208716950,3763488853161210035830299433112,15416493386690639870343116580034716,261155133526676654541412510,222466703393909317098969248,304676020545159103629891746,74445774203715787254945616538280204451,422945295935116744489193141544564779580455086451229033058977224869,27599482034482358163622,2416716488878863553430177355944,4129890079943263992403891165353,34241282748907394603179,696982703330798934589699265315005591984300,257528946742000473762338990,274454203490631046900324528,51629039844453524288275353633413194878390703081839810187663538,28383000827751019982483341024891619860820258082865818224359538941253425331,28383000808004161801074835921526928083032450435195769928782583645347289268,28383000808004161801074835921526900860443096760118692858813989103890372789,218839483177187659347859639,3723877189608053051911195859129,51629039844449139560334124221729433422294351012386292762974394,10142413177601617588666006243121342,34535439789602838321343,85080895838114635599865756829499791553,2386991415807583766335438624963,301058836456188616423282884,2337456890013122232409830594758,270826097397773511752161480,19797493857452180447155474391046348,3109856504005751019983640271055,37634781048553328580816,2386996251510862224852137547989,36749337333015270103262,291376655703572692219435285,51628377710591225099779849454395033505326111882434816970627425,51629113404246428964977887947633197550119993053374277102115172,2505892906980809517703680072040,28558900518836120726619945607928169,422939670499429402646465198097378110889423011744088188260787198338,51628647525590677714315078048210392648594548217255966805367209,422939670891748261108668039953106460004800550122589308128771479997,422939670891748262570660293678377051917599168640870591737835592139,2486008486096732184740089797072,2505892906980521313719565851096,168165922332988157730297951923376560603,957896682291167168061555064985330820461623057065974237,232513984762348091895141819414421124508772143784971157494776139563905909561855]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 6570229825935852427626471302454535973912526577305863510431169822784393274471982958017127551884227623010052913675020149487290744962493468726803348972406491320418014985457785125993604025180036792973835828170544213304240881221264228586025291610444029019156908708982288878095482402378787807139728272647121220224686219230408383455063857842733625915053725502783746372642026822492943032645395879931363018977769042046628588528273680386556419566611879359193509110703509435226054068406486694406721948677698914571839856713277511478006996998793600526845314010926985434036413327501634291471355442022047197659426856477986525431432619044869406980557084535516521386257595912267348868804879808476638033253541687134889209154040527827919866671517482718119759349350855452352799622532180801946584841455504261714722897800732830706624756541117245636064293393628309022761347717475754478115943532184040622098940156966958575427998496237018320636709072994871494826241415419229292025718566852786689957864272996177662186195503442883825406325933309070171910480758928990415176792007307981348796058935416291733819860826211289271696262980472014712244622511106442882757822830825006638312579464610757376440114402344355504807029814283812098865341563094848306184334697580481767963927754803713244680175039400517604425959535724314754572835545591318548985473748334135934762001985777163655205956817677669473322879944431885304099603727341795686869733606344524565231757363351914611880423104234803076716389087035658702055050648735328272876180290058766363141470651398143345788796469822963334856912202429218128914940430533205085110753798265808700809457644046496817199655364776056788665344163178245373275708050858296844507706439249817371684843778051784527322388359108435800226888076021912878959351475195753946450978681620208534198492356490459241536650409706564527914978824806988438763619586735282914106465411305086194108754388673721477182683341071896840901542035147761292156108038571404303056148021281238516197256431879683100864910900042900540107436072250157099982345062438437679248797625502013484069604674991072949048873852212384877165381033560505259105911813776219922276054062220393958931866919194570477340574434796581702202086000141016179120542547777167859381135345446185840369504626633366162858961448908845590393826059536864809314461269530681657464271107996374546551816151661555847736961724444657161356316550722473428489346907365854423245979180833117333784930945796218544960376593898600536435507638997859463149472517784525277576610246824048131742424308238770070190540947245349762052300662169505007349958759845895606311845446851291544455012368717406583975697667057823619244921674889647754492748222263171824660897605751902493367944980530477152389782733705750382160311062097155385078369938410335252283432498151831223932268176124394049291177197866780480073326699464819905271362406683317181030953333037733702573308243323876104306356032626331738485793610039278503510238129568558876206521972600909466659803610930663099629834262342504017827199673583308560451846731198523514152461729137809631903897565667439079097753677341627972059072383420294690471790119544386899374531072478136410348904915232167827717663217220171919429547258170226040952955531274432268043786396258012810)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [6302292200999905407687969904100951401410838154755599276600,422939670205163312729017842743184032769853014416075399672169273914,217632326569434120623266363,1285031179043337982554932309686547303930430,305885979526585640750291519,2387032521352044518912463149633,2387032521352242679496432884290,232516304045719527008376365061504001966893578663559403126832935233167539083844,11151712112846314364934975364545932863846324810,36306507388855183972944,2476167837747515523384649161297,297428369414349415783275091,28558890586300848794977315641629268,297423794045288006176938581,302264220284781517201021526,34979170576848733149786,166173459780896683008791194393155672667,25680714304861597833822,422944692891991435252217893641457424522881307910145943399419910752,302267762492004611255802465,35049241881443712377145271124761186,2079970197102013431823213238884,275661652363574724636482149,275657520292902210743573094,285334093019179959473773159,2505799807147490068256904485482,51628623005672621085123057429930162816270022615136172875487852,51628377803382330321499586492191560783108391292004980172823149,2337443590648406740186889230958,295005647204103770776640111,2387036154918913922263687666291,74445774203715786664649797383481399925,2505882017350193135371082406519,36749301299813494135417,284125314881608709078588026,232513542969675729224739416743684754092340228750380038940102626083648369367675,24014927624686742370886763183381117,2337449635720280714297320446592,257528356446190115056556673,33797732162838648167046,357850307612056555664677512,227304768017763046341253770,3723878398533872664338930375308,3464771153301237276888923834650422730178072035164273240842833155627662,3464721778320796000454665689520071999691475747996701024370757802957456,264782501767774641478081170,2268154009510857614275298368148,25962752021863400147132925269547670,24015373314535170207209913720806041,297422908529501671079778970,247858867972308196580268753,3723878398533602450560311925466,51629113404242043478784088561919024339169985489643778126158558,217629079942488143663766239,2476109802076023411421133740768,226094366260204621716724452,27894846077250054003430,51629088965133334578000190736054809236123036871317997428710119,297423793973217213431913194,51628377710591225545876425847151596544086132194830521187212013,422939670205163319671819680539865879136752490065714192696388917998,33797822254624552360688,276871759909884328860097265,295005647150023189973277433,22717170368644487329768272528841467,37634727000954654071552,20284826335851861729320266833140481,37634654943364911504130,213351479155282402505389974711704525575,30506001937269170547213320898517768,304676020346983128644852490,307093871986212386994330380,37191897052389272591118,22717170333583424771511195684870928,308303831273912283930991379,162181069700055300785376177381485386518,2386996253282290156061313080088,3882326258719940343936451812122,1862054061462415769924861598494,5709682301696517132684382637595283649372756772,51628770170142969698806488680105172978496383910597915548359464,11062509097488693951017125307846814380531063594,33945143977044304173867,304682365846738904432778029,304682366351142062699191087,34535439789602838387504,28383000834333038089135593926083812752258991040542990546685050874037050161,422939670965385880436945085529548917100848059853072063969933695794,270824768637645866464058163,37488323869908681136950,23319422840687685049144,307093723817705459116809017,3297028587833334586,6302292201000083878998394268089469014997400111190658816827,769322778442371270903822144025968141735908179191307068,51629039844453524288275353633413026518545360270122423906769725,4594082886394813246,3927605124642085695,37635645810052944599872,422943086052026892338860875947860667194118034778011676210898443073,422945898291716988916702551257394783125574123096609651263096003395,37340443892473248226116,51628377797402231398413284692545455990864937447642470374742853,37340461887071689808710,422943086003002003000171178707349428942816279026862658244190706505,27894846077230726388554,35569556421802632584011,422939670205163312729017793739200126165251986007872411846845963084,27156868263103848160077,37634745028553745963854,3464757989264803248125348478693880236986501349800152041692272491010895,308308554216915279507200848,276876482798848542256012113,302264220284781502705277778,264782501767774642820324179,257532193801309606060923733,279289021235282238562310998,308311652477198167364377433,264782796915679820830972762,243019918301084286475344736,2436495720228649453464509324129,3367328694677325181649181907810,2387033729835088219379450682211,2169124850849731419436969728868,1881896165367509749794790808421,3464721778320796000454665689492846751638420185844065203074728769919846,28383270460127782635296429072215960677383550231384029051803150207830760295,2990941722028486155076035451753,10304672454429650234265696719575914,8600633083084024112648552952437611,19797969280835568923860868998011756,232515420514335831812091606131440415038427398168830826765624928396457670908781,3464772801216152624616643710838983421654316532227570070565802369915766,28383108700452198909159087908577009432989215491685875525801107187167435639,9087618921352024811390322480585592,28383000854079092899622637699148092107162719537687792067409817059441548153,19960169089388443691848181800868730,84415876746671973370733302711711669115,83086567492511346599498405828904491900,84415795379343029543531424819310107517,166172891338591740477356867314714221438,84416120135610186781315010644698667903,166172810535768285987940306368754326400,85080734143412215417198796830121139073,169496691514600756586147933799960255362,28383337896203787335876080303258516083927020678548812103985184881960590211,1904773562742426525465749712831989293734176760598489363992442400444258969135127428,225987908146235002309253588375153843077,1137445807864647083870656279453923267145172274601892742,3179183572322485750752964516743,37045548195469024041865,37339633152170874706828,232513542969655982366558008237485173898804737312041742244329110966555894913933,3723878398533908723924691360654,5709671416650406791040807536877792238129650576,226095842306254599969643409,1904769038509566904334789725082516941947418832002205453248389508456381109811583895,2268132247813176961412035648408,305886274782577213576649626,2337514925536680037839022496669,2060180080992452322434877004703,3179184782133857213492353768352,1743228743095197694121862142883,307102578254860852318477220,3109858921414614328486222699429,304676758396687728357284774,28383135660400071263344049438998089384710354065027404854891085728119561129,461847149182795861154798507,3109912127876279968501304204205,422940675399761215853760569266967179565843042103895024068386397102,253902993706008952314042989545632242608,29517817299764519410609,51629088965133334578000190734188669096262054663639663222496179,2505874764828293120124231490485,430393531643407235837729719,305894243703966059134753720,422945496802372276862977562494473820625493995624581208485646572474,305894244640800547561446332,19797890041790804217986280237177791,17850550900179861893186884204633027,2505885649735408130073004252101,422939670205163312729107056618995422713482109545220562706037513158,274453169950472785764129736,2505892903733876423708277283785,28383162636802588093784072798190119721564637786773668202459241744864418763,296213834703536110908840909,3464738239794881534281370201590477661518272103634423200124508141034447,51629113449144123657910760949839254647753514508161284675247058,28383391788121736136698058739786733355095004552903442549379018718767782868,2525695107773648283055474547669,308311653576219420471172055,1399410589795486789484453142734697555499994,3464769504381519739911202774483996059624571756204744348521632168713188,2505855422014891020492617423845,1842265156787323341012868406246,217629080951312053723339751,3464748112821882182514641983027862797694618303941476605899965969243115,2505855422014873001692840205292,51629088914249694330912811485186338166755888393759240169495534,4169488446050004713983294315503,2436525943521749829174854392816,276871169560024181851692017,2525681805457057358504417729524,305892916078840100493892598,1285062420282774250598464612253345570298875,305885389230764286928854013,301050276284162520556805118,28383337879748340028152963172488147059285844493351338157348130522507025407]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 10810894515715170418145942472280329191807431236344897444326627596280204695324945664326802922930611795077703390256423160203715351657817736959963597486805241737654869115303093642455367978093379343956013149679415436134222238604056926047344305365101075882417687939926995609322245519135087713473252365197669807779766621058098284926111786233380682192721506811568558971180338755072961749689579782360092842990312512282265128014826818990757624278093340061275981641738106549898340658221479453155866762363083085022308543739223197677433740779027409332601849090324281292267051289168198039144177049504692548836488900535108641803037039401386930144011463999771933774216274941928986589990700581421507620117921929466038825570580888431258391241817107679355221454214653015501684219506958038026922584057906718701037843179084028948512448400477129391262775667023160500603468683586228655247626502602048356422895727097442808307207790235047953028279340294404524548465836939516242988006285735843627974263185123926134336011115611201071814232639173907930299725164343172094892167267486934275034042887317087118861770245360530318921929522645661372069864091136521375103420682416488108327240482845369820129282707604144590498715610730212214425803792004806276930518144662008521885814677502839812955729270084611938734218349765340647001285485942621417626582222148348620436458654123293529613943938082583846265634696230928893648871461221960949250331235464361617139392368831927180454855995968401557626050007839158386054379828182398583715569506641280977778969708510974237673320964758100783550898822180972711996674138247348696584355397333791109847087882852568174363119113425478675756263067167742423889542574854976229635195240561641491727042245822950064530864893834665317639467477944565179993959074588291882633356478264084867833018486201940511483195676359330357276908494390746250210453194859906591145904245106419355482498978131326247187762731624186407556962668453157968314522677175184656616198126422449747891356114690294492982400459364634045273691776619460503285632392841730837053905995958124329881557818027214589522326810692465993670702685335083639334724799325110564737366229001303710737470039004805296959675988167768909696760828508847830568497905378480070619199476159841251281516043984922742662056374404438501615365078013666675391162791098000529344984711928920155333044429930513001333179912599809302570706829600969717567011745490754964292851951971893798299513470581141315768933367576643949758841805063420596402053291760900331528950872787237245816161032538847873214647881536095599895760342294484160278322522843463674340804287609114017200657388676843581269998888252273221100495822470613500389063461499194610819943171276700118221408823786616657259489874010069418303386597967944346142487850130877500199752511473339283122651493913934532275447022742934155224549530242748572155609742954729861175005632727352774122112640207235908830654131877061858966113829140944585066623124361881675418975881727983934422963062042899422100243961418561743502700970966185952234511611041781264476649709988200722817916003559445182129805247960543364479327987085302476959689016586893903083575774884202265673248816438129557655855511760767238888677535347090174448713640953739824125211187526261912734788543256441608535996248481266082288682017233586718467020500760334521681200713799770067514096347440384202578379712302921385304683339564013129951020374428858126599462248482040263835109240968649000414442886994819777688822719378191186123367172267207879534842046615749217079253485255513314724116955085638510491388148784051251818122456384344217835685952911964401359622823923909269738877498721412745565585974473001258084823933327328973310248697999946134557397830532425380192599959278111006670860)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [295005647258153567937764352,160191284663678515975019082395018632194,3464721782740194408182172182314991273389599419797904358522802851322885,17201464286141474253042658635291654,302259054493771569484635143,25962752096817538851017276697385992,270826097595949486737202186,2386996251363792715008245799947,9220163709346966991812824684400228534212114586002302737424,2505799807147490055062496517153,7847134519389532741413322028506985564985507555043349142566,53515066265726072797404765545854898390984105860519691682766337446795747119901590716290846888325227062632855149628,2387033729982698209564119112765,2387033728949644492846276320318,422945496459093280824274188890999179245030947825276658575134202944,422945496385533495959373018580047421807309333498612303734481656897,3464738239794538255280216421017399531768309400585023196670707369286723,422939670205163316017619545084719389355198416566718683935998778436,422939670205163316017619545084719145966283172746673596568983346245,275666374730057602871630918,16771401888260292465008200579203912894803909708,682521274089744609681354678340092832557003278161812557,3179184781248035129604697267278,32322569069099636366510,6228744399353062064974015583233096989692747262718559395069,2047307549851606683903408744211858228288767,31288920806856328879388,37487819466750415641888,2387033729982662174168150744354,25680461966938727554345,28558900518836120726630953609338210,3733740806661912273727122775395,36602538098514863562177,22433835080338885352899,20852704106288622800992744394595780,422945496557172985939707425723079114090553387784099908092722814457,20528135976995314944658188500901373,20284598508946780689966630609526271]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1475749134840459308798156623474891170748117979113777120123266020474362192888342751010526414973154287704913882199362354625309734871021319510436245864047575489399387415897802066130073037934326812054545590740941081583149522119665270786834591218414425915328637227168956488407732008398738773076663176953947328342565886997464829553093854084479275593157399003721444489145067552392728920664896606503497540054654974082656548134279988721984999855571931856706803472150524075963029636102646048927701315041479068408611378575439223130727764545779318488057874250929324372597323419954019670407347737099476338023247185072417057093624689234430539988076569654532563791561457006705009808957101212078067604777857181715144130083605755641031471289299577457423248082480926636106546184919226454391728470544101389125888014184869167102378033089849461503170791188872913504937388098469949725065181484343634850978310534580671679447056666209503500918179613530053682667253759633680020113604884899850620654806250625240103500426329863964688846486731917271688651036060445119589676302649046482483031699147606525822610912058237172387920139234275505537301168649456677464237416196095014101088641055705303259798050542914339740784500930203487843199820144843541765039334495100604392398126142749137349090805302921329961319059624348171697421508708549016874200624615060260502201439619873633129146652052323295551399268943142848455904520179419983117334172004893832818951921688019445365468563348060598739083073708620211056858342162004119635361647960965607623424010295783251579972059558414107603595746818698639458023286465284786725863524299101844567450503915109181959136307518286749160613484597937024295020359912276652258022053163424290386401776638813347292288457306547476389772882840373538604626442129360253962575840736291196591662210363760462336808967703574206664686489343239883350146211723329129365876314183467544037732140488058952725538283218230876260268045367430488817041903006961221615041662478634747438727503449557532626349409494868348795120483125595046269979667323748987010822342450980464007285303562534561773181051059362733476170787376790215292476939288048942329363407722117943517847032374197768335629623030806993589172174921256832240228021879891962362902440785042847318053733897000863937317366041422671543348918116967709076588872883314688914920544820669476986375571298899411864438419016117628789894851651859574289548246116240339853228515912899338903453349159171529503919010510947995725899076707836231518065256924936748864718305609055837940887818652887144825100965489290688359377833188248064348939757901862855859224254051220898244506637979849947985861825993159370780706718245484737107264259586603264022037192828458327824285877684571045572271823866110776707881878518789734374756452165624114907807444487180893003624677704234745160188736290134738776325575394881056187231622481299676517906941346924620121024709089876780648490)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [290175255597014609049984533,20284846164660534773045739822358039,3179155757435102593695609921104,5709649626614249296138148410325377285687844434,3464721778320697893795805417707466206001947677251857706769677248929409,422939670205175293023938912471626688217642650017935011146064240258,2047298243956848818636235266316088815394436,253902021745186611139288710,37486918810581583503024,270825949751560991858007735,23319422911065019686585,290167876593017188353613498,163512407106055497606972960848680132283,28383000834333038089135593926217617223450174779392204856320941043072933564,51629088884306447268777591688834104150894672564686067799563976,696967412583903371714232239643079863738061,422945496140238414563878291743842684528036422628928150948763541198,2179039251643496560531780017874,3464769504380833092107291322973491074314467458051262344396823723908906,51629088914249694330912811484050166691337387100725925754740523,308312981777786339131891545,19148783571140220876688954304929626,3464771155711325488411148852066218712195386146511938313090941663977323,291385954105731089848115054,297422760703314519340654448,422945496140301274115121405251266410670682782480770785715424632689,2505799807147490066057612795763,227305653569578170133159796,3464769505185086778895762086028404616278787644975002734250878447787893,1822452069906255648387078725495,28383337896203586493140484256301099488274251766959867054467109027006685049,279289021235262444668559227,28383000808003960835709654820540704536369752049579888843433616517054635901,305885241656822690489343870,275661800874408003436158884,20528056748832210384516832245718951,299847992103141523242327976,28383391786476230892729053536551202283034922999542947797858973965918445495,422939670205163312729017793734547665811778340513645723215752175547,422945897874749481138948786355581493212387804075992094048024567764,276871759909884336914472917,3464738239794243989188470892184558270166570233712067637208172651192279,3464772795389947746495651513730922717981522891547056063146467954892761,1852167466109120750239638462434,232514095190243565412147581167924230439385562694773041560101672794208935976953,212694653632320601118407311211362623483,301050276284162521898819580,8578304910837271213466519785265216464043372764307496266507643114671991015043493583504192528752639]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 48738371066485138074114563722939980740065154287842526424792744101263054428367283868941920609845927488392942669632417404553620295286734875090089041990909418932142224955606914546333436538293558716461936298837656213232245137909726970512285097172252493096204436215736573044693014838114015913255934498307938543916835568780703046968647105306415963563758973410784583967947907798153366490647049693582751209853845105309276762823224141152163693724003708213142510314741207417861930090905941230483060291991473716527086045967394215412534215191771483436959380857356757834920060481952344250136238266900648704080232123687688592374993491854049606176145071613237416276255268021834544561282252630250374514715895660835588270980037320586841250533168567882815991674291944933972774573654914032500284239316069853753586959783531040617730690214767327173120715368503600813377010194000934093094049111300555751810508519009431703281126427526098901885884382506062815468948941798678698765926254056476761398208298424553149264703988500169965530460885292921798063559310966408944627461352111199242637030089619194205648082427144374384285979690895214936782478668831734316284146577256700782024181313203227434873265229291755932993568070296399373123804697347401137516902362776885945421407804133035146038675412820515023465754014919170117978566769009717884207186734524303793113612409539128721710461835890929417887883517544176775639786376464909356234643676814498528159716300491841685162842540383309722844357145202649960337855386088768434406138385863900127957521064717400545609603957584937067486926439225282842461669386481448116772995143797886005306656668822065760173703279538186127510681857745562675471245366631685884315693373748131895529680860894911684487826085949648102800659013550008028105460873394278194122045002316980787198574153554269114625714818825950502213087035892632263999522918267387923901912461275777960346588649476312848597245429261300361050971609567019983085374491392978783503424673181440502006233005843965866611968517799759055182220618521266710241258085680585815197251593240922519905913104470065140427667211643151352498713771712102578845086103195320008442515912050931565479992118941868655015244188871540170918284753439652961227118945750234141604923114184636665486692136358038990798996512836695390587598771132937604925428111054080438022719072111091025553732162392457394907017490136773321998476340642579758216162445757435949154512913180545674177670375289238826355886228087350942725296992094157956306666449622935229286636785602875953740328990999776445701237737480850661827978311043988263177608479344537304323869385667565209683021113869416572694720097964673990160293621859479955126477553866669394680529072572611446250021561485928295774037529520817153455037779623962685625610927580741455271612095972294128754556399977119895000220865613071087605562525370818255492809045013413780355968766267810578264473234535793476926338243739043210366937678247932800778576897677258370149510949389455336591112928821774489141200967629)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [25962752021863695240961919449341979,301050276356224514788040738,3179184782133839161700247707756,2238421687165529787589800861806,2030448969196167534465169662064,2030447760270347919835995938932,232516745460840733591341808415146226238696718739118766561234531079859217932406,51628377803391830126743716459620986797140864895515469897048184,297423793973217179340611705,296214573077765996479422588,127827007803206874396123646562470404104657876340472499043761232341885311892318315827470464,1388518230497150359338124037827282993127553,2525699947904559663630645043330,227305210955813391914639492,232516303749074538995161308923239289564874923569590464455838602097881861365901,227304768089831635495461138,3723878398533368230394339828009,3763492480380958365525756191020,305895130102515090966094126,4278471909355921905637561999664,302264220266753909519622449,3464769505385954034430694167522211661635413078647149909273733326217531,98525421884,257528946850100063522169150,1257898213499792219662293147968,769322778442371256279393325270852712878236951443251521,51628770125233946985347501530761708451629868077813273249849668,1862070986719092325310701674821,28383391807867790137904730988082761736258949930899724484727990008346353996,2525699946428766116524559081809,2337458098053444077306006511955,305885979634683029877072212,1904750941136173956498066233025660893798786891296659951208695178452247064799748438,163513705180270131314024237252435714391,422945496385533495958837768028175462441819979201187798539054653784,164844150140446770134434710692234764634,170826163384637491978709303207789994332,1904778991269632083676942406919862513460447342185397101712568075675027624078647653,302259202175839142352953703,110356130984212423707652364366750628136788221796720,2060145020667439529546261635441,51628377710591225501193242423776371635496616431742404227113330,2179039251643928925887216886131,224886916450593578097123701,17850382531872038398223483368841592,25962752060549764298607201159258489,2505855422015125207673240854906,354656233223312777334532227619808213067131440381305094179056680760461860151786,3464772801216177144545297386643860549612828565903316385016150532334064,1361291652161314666795219901747398569435633,411413906960116065362176087948939345156902728571586496108327903743]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 2242860578103163749722841417383390175443990112862293649075959016027877275596478681112683326855415533109203514865022958651407629685929482652451993855448211900431725921599194857064950869884079654199667455384243652234455286212689725113469149908102921191610218789089958013199928934996953199896109589786542516008012551489872816331034969421061132931106960826734499911161975891409411161265516005879618401218728709704670629680074541780228317137189520759686097065834503104177002039304177664275118115754883485185881195822687056366581987851062165032514380852398598432283642161415918510319271994356297697473296549439474619803224989383565122857838527797781081211443990382910736779937497542202707491534003811358381633884372893692669412846086984378727148429763019159315923672592263668708349760474428315494941742726197688489752432989509067381321732791717361822864041996647974551564601282578379865562874237835384620510148451865647840314703230738235551695567852879636629811145602134097667621834826215520912341969456756820525742090971821587627311570728292224101055860700089193931455255407225103004270068173244827245575122443742858681298867239824738669372541798843335923876502088988523228388225649527754959838531677870203320621157996681410428570144413626015482883110993298034199809189808657680788740626340754034851512573604599917590444459830751148584942152131577328774651014415040532149566082240452580521483972158700723330070097705264296556870645373863900372997639544072118444851825785994642206806410146237854359089723790939585994133872137237536144994756431529173006034040403390778411027574285563207227282249243508056522830628531533752464093225380931920080774762757033037040177285796492743071581310007412384549409548694304937628594421478894057796813218539751808248396137761256978025604437864740845180397107592585211724862638861821015591722459132514191450075694358964691365100303861180092012775789674811348884547465030902171490585961595854078304139481375004214920908608530515946708409797641980332383331926729441111734825844471841715412068856092835761441027903195767206549109865733841275599234796444444106867613373479498615903829417737715373583452672986707514217053285671026221771203223258574867421399830583073363054958337680230209085891771603230543050193530903820232628412649585947317019305136975467938802230162194438731128483217301026603760446193135981324014549743878373373819380411081699205024305625379085857315902936359126114248269827988515851053186864410134967008783169436667060010505452453368005714845976260208286183545057877765286078150945493253039163097215991075448248939431888492205562793745415612246519630178319137929540970081039133107579178310583264256751364084601135352802951259417138230989125412835584700584633085812396218461503674863999795730711684395545317955828465538319073998119733185062316713659633909630335145076360111267972006961831012985252799990190256938282735062378612475523186137055884780502058450753525217450182550567567886892653759551934143992069858290622121834574937653128893702323458626804303151439134698042750012424336806345365391344)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [422945496140238414563164488228399970024984605536357912715274887757,3464721778320697914751912332196389186485682280439792350691822308467281,83315585216033277548993429352652483041401502704210,307093872184388361979372116,5591214263460260468695591598756815274880002630661866267241,217627899927345770741670506,51629088965133334042733298662477119636086725657573511054795371,301050571432061099081245292,301049538324314381729178221,3723878398533872686337485447791,232515751771187366251805374386701693638296282195138573028217831867873127342706,1904769038509566904334990494252348390009913347315969945365907509023779094896353909,3109815400085126236027799544438,28383337879747938171012323236740206675604456014380735261787246637146743417,1812555803146926324958976582266,3783299521305122741461758976636,19148912316906225125729595191337599,295010370147117773816504961,37339579100177643250306,127827493566765329466338995443331429450523774167760397965438300958847553675087316958192269,224881454268557399518651022,28383391812806715001668238783558753584367253220912198002747326873893905039,232516745622669531615973593310538936325140037840916051216278677007096066908817,3464769506390290398894798861827897018432300266247680872552683705082514,3723878398533530359980925166321,3464769506792024823154752673867943014489377180571345843831568847479702,232515751690299297924146929559853687230182233774312983088727275192807052321687,1257893375287558382342231794585,28383391799642276808590518854103368324556985263285416019346016020334945179,28383135666982893599217041878022193815733381663024246698308846568066032541,28042221911050895467423,3783299521305104727055732286369,34481265074602114824066929286816674,2505875980691043282784682943396,2436495720228649482054496199589,284124281611710407660217255,232516745622671177119819746784015696304649262705839986574961372309142694142934,159159039585805008095383140301968924267558550898374946751145896042900559237989054404240351,1904750941136173956498066233073554302721767642574044946777169759647646558810416096,5244132566431004603373634969333575318373636738119310293570650147791841,5405892246433908442141637059855693102415459604654553728457271809287138,5500252059768935681422971612660289062030366222671558699505674261242851,5338492379766031842654969522138171277988543356136315264619052599747556,5459812139768209721730971090029759616019910506037747840784018845869029,5244132566431004603373634969333602570630813350657423260935189963875302,5298052459765305882962968999507641831978087639502504405897397184373735,5351972353099607162552303029681653841068185315809472583495064588788712,1904750941136173956498066233085528385636441508254370676673275922402563247300551657,28383000808003156729013714687533676765557695595024796820577794400218653674,1904750941136173956498066233085532770676625839548496954530274860183177053465682923,2387033736918908172859996251116,2505809480620118356939592213485,1862070986719092312114951922670,232516745690072690297374609797570159583628565611167913530540205738723737117685,2773165830933891100104580146166,168166490389003820357635518839128761338,3464769506792024823154752718469426100147807620582182211975283115074557,127827432732370699905688632216976109425128939743858350637400945047150185227232784074187775]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 676791916908579620427665925934649368471129745585506549457715872189318733456998311900502184089733047339663051456540093842778182840588640136001527458567546589600285014883057527061639529117954877273084779570308441496745015562666671554159878522770372410034262964004354013884396387895210885543499403736054354372792819297087021450295802553318055657042294456784327204436116225092737947529384572752514262808452517756566583952211685243114101360565353336423569700925737807639894663865724749848837112122497634246660279277170027262159992584036390834705941203253565357848020404904341886822425036657340927227501715394506618347253400557011281235210837054655962701468878991414287843444688247071091937858479011250189145730600711014051803135370660379504097282275642524385094569753742770872343904836226118269835468384031586336359000420463519807319751312877681816419519748446257749377406748007598778632407244279985844003877504923765443109989205145225358013802263002085632896841005248666566795788313399348885347185927620510249834373793917422291806665835794713668057324987904991499462663624818408888306332323265470971841511645073110907783831739382420370636055889624503578835752455160522462155177305755155569064309084538001349763256658164197839232386055587254828324119385649968440706835583768362456820541540558879575928074850060602705984667009334989364637204426445908826205828157374290605133892868116009647165674893187644758050420054392679656380981633803898361775703943032069855191578925843179641151388411119330746251595738025227941579846703178098507681843705099950093773057041971457121463225011406818282895524874073510462880080900239132891313878813782315139824003823907273987964756987526674659400235090697497071840777804651059219558865839802348857320489109991063821417005335800134419490391339519082223572101382417049705774526487012516531095029171186323127809186283201812253187732989779786541618589221876362403346172571279808713248712834175141787195480380660472087621662103813979159474060138478956209826494042827565877951069381021927749496098874778838233121676218347829455623695936361581510247031131823301702397176470992151113877545123184142230366822003699931596326729108179314890763179151289609847131574786928454758604144045379183230461881026827145693196518221682170848427585141495439863406285230974488519845556602857972682001296166338794219983899834143257523524470147786186363756842929278564049198507284383570735120135359148509054854300458543657144622566045984719066550386922941112063196424780984324334695385679594060809975122594395305249488598270771154533832563756216434846955083791019937402330161578358662659720765155883959462962911335484364939668012586972074087386187583320823811615070429909704229525452684426245703976958397172668309091561123557846969833471001006066203726864459415925293464798660477553958952483168062174944258247551985306748201163667272932142871091819669644290723210042543755859041481580037654555330703646343257535139395294703641562579481827756990568502199143639490321201101438456)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [290163449374439498061227012,37340209683285479629831,2337449635572706761707644036106,165508845783010271029999256279255360524,11107110622448441762810362592906628391737500685,15603719709787537051642033416733057995321213290988974683275102215891549090248854283282,2436487257009934314915255264516,56377825827973983315312,156867889700095795934810904444203836836,3723877189607782855722345997737,3464769506792024823154752361630280332519112152518718636347464610620842,15603808667061087889254439065977378859662185908138962006248439234009860397136256214445,290168910709783553533027759,295005647258153567938291120,51025874002756632136419718046027925585653645570229463459603893,2416686261896018120986900145590,307094462660377884779881911,3591374697416238599426454854989802774183781565052421468952545901509764893064538790587189114255388004283842817558452151770,21238975295620831003948002044761356741194871895546792546360023295097522755273737266995793607094083476424664458342346685031935]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 11397596868791535892139261061583480128373330642757555097148257973648966378812996741940710369465109610523259546276544082458681860194630836640747737659866584806615845659537575521437516287861102778154450522383036827428291013629953216927673148124003373370948253180019262249514036467612779090000135680402093648844133349424180237117874118752563837056320924486392933291580794400117907230967635946854105952318291384573979408793861036707157957671592898705633415523067039621402574365686102005844726763614792663222723961888175804331149011193461717983127974591128983858440204677232205909571242036036611086939309824078922499642363598077200805701198422147718674583361314623000636289801381586346137757543757885405922289455571908183314550111553139339730855063525498761191414362560735211970793330659371674643269829084612530860408123512593393426223475097575471325641962057106400359470319793798388693428187989180912825656104816786451587597478311210878079774718003272438672825538119168203857660148134917721061937591262767768213644789677051437803207888839170498878292333739567778569586035451327941220956622663961297426689811808589850166060036614710599279479974663187431269004803508810285875096916551742378652419062960286362145464233942880998804920658079421626893909605872694076221949938838958054462582510672804452851214210195138960437099783952272502589189330923341802179526819464195746167113297580784870047918002874350157736753460733479051663243891673460155742139397976718312268156385481742847449823435958036584865943463899190019315095567431951330644635272597914569205589922192863563537710213845039164656907567709961529191650686161518247643167932336393656284453453890406706386276231560725065152561962570658575989988272148048988040043954660044394225048185586197459177953118556993825754554742816050565328246306262619430346426542105608007201413407609042301749022072769751745101536668168257185142153450775248913889821437797996102446103669156055118564677036177602127869140958547352196434085482845929400076565608480291008756174896889617469801285040598142782408676962736872242495903713464172381812380219722409873813731043806986241626953629950460786164672529825179632783502800028875709926787635448449805203785498103060924780184804433170465891324008367506377871179315234076631444784937246349237685419992435177322706363404130761247945660349062269328075819486657956557044744961079958021257316324569382702464048948159301904167473807965119464135145850740756022857763172542965633802637465583910099317996981682585384281490417733055573938780918471350848405912244476361595430252683125775071191294548611187785870384217273556636173923254020116576400269570907514576940515051506525341689884622212912027709149058015511405690416147295912765118792860659702455273557535829200580669764556454643410511202921609386000483185549168436541826242329761127886352288715326350543148305051354513891949344)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [51629088914249694330912811484050424193748252019596202167543340,3525799527258447132141183706713,35130401201400319330213766554756702,37634654943360616015461,27009276309283224037023,156867889700095795934810904442861430433,308312980876996044913452706,2109703727635435256167126378148,84415795567515961177601501204367517349,51629088920236003743927961015259723493748957046391128495892134,2139382853850607218198875580071,229719372759770959008474793,127827493537112603407633394555718026227829018426466742125243541277610684729022460823119531,31732093114755835897518,422939670205163319306488910814479866997469241566213561416619959984,162184315222353895374032518914072782513,5709655073123041011194576762293204539349116594,28383337859994450536412848314894510677398774436656231905271311756627846852,3464772798805843637950812553286672335181885699013395480271804110776005,37635321559668350363334,11374665113670900190182015269214943805320668872,1904778989171312400570601920447851374536783285121997604307915521307874421294540493,28383162628575065184542478164857272946750939323339483147875282023596992206,308310915688428876219197135,232513542619170092871803298252954936747172550863155564273586385895536953960155,1862080660191720613992047617756,26714002281350650701534,232514868320686800659648595582609551742857248705950291183131918428817600063203,28383418739834451841203680561379216487126047757877021083920546318651795175,222469064811362123680360172,301049538378353181895599855,229721881895335532666103537,28383418756296930508286294324837249942514740917655341676658625384612669174,218841106508680543764784887,20689850542070108423207042928158458,2337507670653596706383847401211,37635645818847963883262,28383000842560560998362220955371816661799367832629465223626110248806557441,20689919878800681120893375209023234,2525622567353521822651808229124,20284291498607521620078488072300294,1904750941136173956498066404742993741277337441645169078274153827510510493049759495,3297028567968917258,270820635972375050818725643,1904773562742426512294280160376821472221407326773279951565544324250836079719261972,12489756788864857859382084703101509760534718232,1128509459002616310584573051652843380636621525213259549,257527913670236370182448926,162180501713348564617873144020632086306,1904769038509634304197239070523824724545570478661274489929445280176679942666626858,5351972353099607162552303029681653841636172024964967789584540535760684,167502930630754755721655959489313646383,232516304045686608881558799775800921675935030155177370305982620561753790261042,127825671862579503527065024307036845555034684624012338272543534595500870329730381662857027,20689870357574398318214539325876067,232513542619173383679535703768094634212622056648950890622370839964689253050220,304671740017731697280591725,304671740017608549830272878,28383000808003960835733601525492835805046664746710676892347286026334807923,20447135079507024322442846011008885,1904750941136173956498066233085530578647199078567983102510618586570795434233440119,221260138991747494505654136,1339504276001264583296413718627334721578874,3464721780932192922016966790650582368358906155457937451032269477422971,15603905016938928021458576169487743623320541308746047895329721702117181133933912565636,217627899116645054008305544,28383162633512583462568833732522264317775675353011045285531800010285688713,36749301304219057399690,15416453767772203485967539201746830,15603808676110878959463334556620953642434569261227111730552464208176373942471049389967,1904761800178355455231254768796066755329829448338538158152944137218837499908237200,1904750941136268359102756485268231243603626147301218286970662781189850901769398161,226094661426368320423241619,307089591692989752648968084,307089591692866605198649237,119644719020866241478286924346067396503,301049243086313020036261784,1904750941136227919186572580484563693554833249290577969074881632340760581043955617,301050276284162521898297250,297422908529473087269971875,123632889677110334247870438826091390885,31436548934595548850089,422942885160251421811060100949939749223518703518290855882753189803,28383405305944888504496102310594160418557273482068809089733945749220403132,1904750941136173956499472671730066089806766921749525023533142533868782156528887757,15603808667061087862294491394441421545453164754592830784964937133037546394963265497039,2337443590648406740186889365458,232516303856966982211357201637188936747527481452024496953775763990812231509975,745385576194847825272360970181831409308952672137324504,1047160339650635134480390901383068689084454394761564965250673499782424324051939692279883507705,760353545302884151290618820813416064216716571517790207]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 6156592680768900060205376039561688030695330361196855556512897875723108412236181036084669653549002418869565195870997155388005674352635364842412268147663465034189509003822646962977087597967792778008918781749531181275321167616755808596063107633044870466067757948298483816662774657983424121895338197985690612035018288368747155525879867846476231978590141406329333945106858942036598352791380275698713469142325030115657922027272306212698886184219205735251987657386860001827085454801252465877535579097878025534295355782672592131925930166076569653964704100654469474973969859585808055178448698076125394111736539106953350086654044555339382607110723555962632270528346305512978668437644176873269788644291720426205738177431693699101492288651590350272933650050821993725247420815081082809467249227319095857784207915530112848280084442536999349138622982494538796094801461744806878722687334599993345619170561245079827214023357660317184798448341653229024303048283667278742314059747451332221275247440560817129609057721297208291823574015850642744953983467425551684670141863294308805298509442767992582308268104181036905564124027924196002750370489880942245321700157571934489386070672674752533189308653895763067749686874635863792016295446143179754146117531255950086860028025761993900444083406117001853947365951862259360526994006883840326441447470542034744287086209593595786615053308997730292787655519898856060804584069798938256621526614120389995344447096701565472391417032115842395746333574362295092600931875505314786866862260645571847603206859916661470448998823126991307224698883012933171639934729306743495257827446358130296560175706317522898364535554333589482236268608104695277490023567894902583636052959745375577530860150364131758742841300438482123693316906618498376995377335873557851341354405428781985631676624964006001570985280528799360831356357659333729575613818609159350628958894340281376847762729246101911841918729628675582697573529536854663898778784934772892718663408926877003742687287961734000373142666484940116220552712873797507449621529530991665855490383850312820331823744269635264468292173277452467657908586991609183017906057901514317630999602697394740137972916699706961958627804018576607028456437931626079638696113208878044365497164569796958593981025169544227220607971326314716000972918656682283741057512586649304478530542891611359520682822093026601220412033250461646044052727324783658601747654712003265825850262204459859738743363867204173841685903376330935467801451101741732809808350139192498207902642991426873668783450488158004353440773808622778671798998771505861129323675228937775164603930393098605456580211291318067893615393913198434669489919126373047328387523009661134080668330071412317279453683848080274446717626565660051812431563450322663263936456451549495670681402816777708486804447227183946047280480515174610357279582827739673880483433189888430854901962612520331460010479379695524499349181035854360783880180367283908008394351165806223505287841768765472265635351326693992595079065985149583132150353608772373018080283734200800140467385588566269110978317646625782574335891171708812430638110086852319601269635422776433372060422977484916819749415438595190129326211444261724)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [270825949499359412725262375,252571494337902819915676777259990657065,760353544321477104085010647301873299338678844739856447,224886768011729934822811769,422939670205163313825367089082382837051338769839339540767183251606,37487135018548069378200,28383337879746933050004142012445093353711977123566838583847049670236711119,33650104057087244511447,264782354121753461305354458,760343313274623674438515747765334108562040943325882600,127827493381488032270148796651788738961985569711449901045102404649705664961740257610311942,210375525024782773476141319,15603905006079333282409137941819316143209230510964679374456948324798543767994893641998,70273907693797453310240267700701360415241777278870519299942240937429055589815716186556283361872980327,232514868185834405151749176979347338772521070885994849909418091947110570436971,232515972627062229598670247142474507586349910198938088619425406259572042410358,1904773562190286812784985816871407111960660418560927794806017263239384571177118084,1904773561637985284470034278228633713839096094231441864997584503306623210815891868,1742394607262568984937386479623791860787615,5709682307680071572554312752280462412087306656,232514868185834405352690007264555979822992275159806644198289788694402551818658,470405944476082072891210657946986786178089694475181787776685114322838110349297981875708224328885435931299651212487080,116986263029307291246060154489382939053,8578357868799180475247741062724749924010536756781023840063274170720711846174306158417894970370504,33059159596418252712393,15603905016938375450378520807248964388787511099119975770027961755622644978889297635814,301049538378353180553423335,15603882784857241885673936196330710353810476639255695646326390829149506294773544004088,1210404144890311137375055871534684906413943630214294889585264297642807855292655383622707658172306117546383731395025553757077336185334734017210878,5351972353099607162552303564948570504552490662423744478905981917669887]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 95893332416898356521173151685527330662004593216074547403609597642468021150994695704403754318440749672354799477522392104815897102675161757130695999842589144564559398668177756517249607923553374526616754555039326845834803193356840096581308635381602122678443741914566158665730313392965334316642429965903358074735396238529717107930873429379763624160274948291044489862563781586513201349331955305953381451913474494204502144184207348439780077902904798222961245866050826207390943082649521533626210811838372177422373225641423602613660017730609833752685691077887393841952266152248937583661279008615109425942237188844412073043737707924454240204516192735899706057521118935257176088271044506739387452413034404997883033646087757053979840535454668738939249871852216799083423397055017959163769931682749486719959432349866762809790027988250891550190175582633163325231555486149291430534580320752991536736302003921681526824902645955900032792728732650581683831067660435509274608809111271953858255518549616900923974589919465556617044150646680801156117244226006942189636037728088940121797345751505178415312385994765767235008809607171804053680053240785876248944739133712742497164513604428567598314318398095836607195415094250524322645693303607970667110717947235291044513139279105005324500716235389459082077559623149351338319635767429326006247108597231670915911987688245146491191457688094875132843608263115440853108334686337211270725551174398660136378520024961834116759610369201703225367933603460218090664373431015320879526279751187788177989176352828547970800738432320813864867283036887391652873845193579534853002928946295707412952872747248820332722012607613546834844894333322797906064111464945479057247003297711482023225898702272538845908860650094319701454760884431410693470653230245165627047406003164370484206043728093849520858504563902640040501996631741032030166166076689559416762164799594431748519127376285567194502554439209609271843245372311630004469133399731097201768405392445469648212321793919740955326813475754676158353800496589135150471000389513504696622071603124431129847617588477313197919304316915503401106977473063238034346844815204982430799910403662276971675354715107027866367831448336389705093654237604887965715131917896749860981388916198270154588651243485336507337573203040755662678445647091758753956721815124230607820431066110830897488469488578471122453221831360374970579314315398584470915857438573574027147604783628851338641841279561615236501806617461714200860971753302258176614920524850107144360895748033109483829818147422438803622226852684777979289273073109651771668113700081526668859190063581489916055703970463934954049110786574605231483338911498437818410157057895652773120524815092879709045032481771692442618729367669005991784577327273886541739871654056404480537572198245038925641267338588305673670870729383295551932977891357379311421614498027514930809248527006454129908389)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [6302358062110091571706661831930481706860774829376266349170,301050128710209930880232051,28383337879746933050007138821775496824121449140208993530479398165899258629,1904778086202196169604110955409303517452497986672594714923136502088372212028287934,696982703574168036743981425088602657795022,28383405259861118265877791435820374533147459057471540949367437905358007248,232516856225854025614997767933793607204422701007032466526571626156921057061865,31436548886215157984235,2337507670653596726175056702444,1164699970965453646668358815768650671107319658182558693727039650321597986125137045004394191872070220255971922166050405910722988196084910914317311]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 106920344711053757129629230772960256277241856732069427122085942409610442930838193062404952762251871677518410588765601320633710317715199263082496946183057888144031595587093594979162336309551197056569454995372978407600006872551262872990122500054751964976986418357240244764426564012730874123629275338459313011605612305870824875478025311338151407801413200423712000890287837291958917237603359613521833224137856170069776210185624564574108383290900631227545721538016497359394454496063564762383304002931576259323348097964786688277440950453220915142205417292952371309494929797993630689538652012288830823332247302286129448982895047146846675068756642825028721354257047100940663498092485038378608808230215828521412983921891592229035353448572370128379945205917431980461631994200114934221299092815521815777982433809017883661004175961205300680087237701081578402055884497461825095389692602652207593823883119155782649852568354597531231894332248506918621416805942189671929792781363971925104942125335440959228701725268574767840287672219976414614221769113042571504134895749310692598143990963887828266805370047191686908387729633151875108977546308823963955458558876480948937526547123426372072200670990402815387733123147548635590630602237156264106466523745715969992063707789315259894679782926817380207267487265114649849624597976875757136860750455465737562235841680884795123455927371633154648405937406706602109053919011320104853629868002725864943391708862353586224576774220577224301426856132526025921001509223843316357532228163390797610738208525668044914421861481623665327169840462405824839432565993361280314178023677171272360691945335795178865777476928009985067686971763973724650305719578308406077494571424903533772238240274319314170674520688909300481036139624347804773552164242621827262270018543058267435774480094024716099759457524766146311712007724972927982138725381176157622054191898021692034201787053011940258524359082405862989980723957463459241777555177143803663511836686102613905202988059524250113500414021339915658299958575656664202138224579077315915329469906064592716361251828466047566098008708322815905605955550347508174482110742489369166472285276047213922600295976717516017428118742876060121791663890933810033934781860465870519313157903326695732436840009491986757438849330977308208057348114325222400321542275852571704540834733834511933720879529152102243322413316322113775134171838109307914915142882531633305325430584383050348189136454086749117936373592337866405327283345975375519743815915311252618269761839674859285033770325297873201982406799823716762107833074995677139655182750911208413091454463972564101601177895316809352430179532073556234257593189976027888359671158744920534707582200274368490050454217886368429674513804114422353872063336614209228876543704186274537308858604180217089526217583518469)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [308303683627880109984099402,304670559425987830271487055,422944692965551213175120085657293633031446540996658861524692905125,1862084288445315304944275401911,16771543448384361954536723694623727460388482232,10304702164983951516895837552585915,28383230039961269568453144568679858597081761465803045099497322222705749180,287131422228317885723299396899282103486,15173054946590217608693901331049665,3783299521305122723869572934851,10526964534339662724792410835741005243586227402,3464741530803358631607498048594885546854346121573200867254143827619019,16771489008522971760387644430918516124219649238,256317953139404413196348633,12549970983939244985363646240425241919129872141262714480716073259808624863022100031115371548454132,18499667229616223826485124500434200,703350121950101114930889460229784326100475296181421244195914337548620560913636195239528383971851818446105,257527913670278153499749658,3486222926243858164775181659422,20690167466810604268324402639809827,28383162620341113910107671926616526556985188686689125683721784373503995304,297423793973223808626896301,232514868185834405955291773861311957709228225860097188816818431888377584168368,217627899350856430330883505,422945697301828875044042299383601346258073117373529975770214968755,72450228210301701258760147431847210421,28383405287841123713209659621731482933012179312294722615693666120642112964,1350403942564537838235371818403174439136710,232516856185422332131937471950428471824276412917776802464560806810499928862153,1047147903898251292893716706089776533329824430699968693077173275183843746959828642159303470539,1904761800178355447003330100550418580656350973075503368669971839915318315594952142,28383162620341113910104673655918268456103577760520385221429410240637185490,20690415059655640668648183880986070,15603845720532515010848651751140673668146399083108134649011635159143740568765759532504,1904778989944308034194665461169405581199367752147091802562028650305519347716894171,42074987056845207370935231154676432634419379441630484722668739165709872607,575678930112813719523906901658814887185070060231028111381681744464899123085782946646275716410742397480439,1283608456060359519809678533941554526333057693235596033531010436689479877623657316109508973149799743843254669773944733804272336933998266620784127]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 2245432326786316235958329781821316699633930288609819199796086295785352308649444356183813225603770871020257610747429738756641873774020167305575338121675871727645074276340622262384806604011248786857314271112976017335269833169927012716155109930391341173129496076047444400159936428701865069143693572752909089073220407533700224605128700957784366214923785916632596986333129014080470305287102695588845584120041727806672224065676189658658499684566282681970349037164618483373977572470512826708723987585333174958357528370836529519839400502825373738716977613132434590624853561882797595352995755759247649803848075911504894335719305521078434298315985256667915256199237006146470422441327792967014872130677389996832705343657620326640563665909799374049043758199164565236619567748684522388683669120523487889357446568601548331145820831550406834474170111859904761396424662301430462570063306854429135267787468475141178458917821862509417507160654747054210531612550539232425442190812869795455967564551347582671664617523802701058369932838528409876898397778096048588950033278566933108921161630091873239114267122187995347825083073069855507047714995178831398225475031419419496153331386644908038856580013159881597864347055283524970297463030760190357733440510775517037030671424973814994437503186659971706545664038523998017380842151486388833385136583002943519419619997990666031816662441932626165388677433586236840386106423479028026049667371481229445416617026687076157210629317847415284133272480472731554434917871421041602450472062671643313753892164095217342065159463499815291277584995570877920092951760357440395691721030443545492007408286006557146064350339976885220178929251724663061399166709651526405399568371182881486794177128278446350473429258761595555989593251885562548678303590973259505635595295898476921579628788154553207105646495927343900520826721518081412585483551924145537161187260780132315642512464324561855757950306222148202459368362506730153412696339642294436430385238052139445933372720931826778928869977993510553714023866624617365118783340022108162983319266060540944208700382217242833032731670622305013056973579077716346446559516186714478177284476205941400037884423520473547886272928171551897168595406085134229713966059342858925609484552327869959578514622483696452772762478378465072174466377015013616539415701198168996291704145999502852344392598017939699772120074668019522464645277961872229254374558376060808727730505918450915454283856018664084209995783298452836200832409404922659717848939883913786250442461784983308529451055612489129852970650490260579165445306478703794615868310325589159739271127580172309847089561826449032022135476799295271382852864136360978109200486793149185909891130851044830118430913185066274321740092702752363181928830659633149491237360054035849039560130938456871121990330119564791220939333634717229554012429070021488906049090131238553643048413999510443031126522838506112405291222263562773831802499071337215390178297771872748496)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [422942081396894364209542775987359359884609597778299983351455297489,28383162620341113910128625841590769909743447917175887158281945099753369563,3464741530803358631604940420729556464151123298694099352617444963135464,15603942070406931391559410443721374751416299221692257987930192689965802705980444520433,80426732188102589219900705862163673075,1904776275515076784069167987210691588367564161085460094630076114759801909846257656,127827372023967817851587757888596325499658795657229578660014078248210094893082444206845951]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 37423957761953933455849163010651519680916111815873237425135377259986478705426759326898049035893979269595374872281972242271397085707372735587920317298208404560039306227933745881789563466417544628417367655258357263183564010299316991142101378786784430562263517281510223820063832087436821575532945224096964965333152036286915643539516660899382719350734845493701489401636484839070534290295210765474509622891199821861469925555759477975945160784734748931724338376841444206114145727073364958491850265499132825058015399135429857601398980102513415335477001920178788831696960028062252111071442796542524551023100995631308932148437894521785837248536982625536543644995757617713159119264358062811868068401423426642324954887775846425720330086018303472303168012031460710955494809210538050866175611787836063486840150669077059675397816064006008099369235163534708871312324135661614034812681379905545921776086219947087522347196893933604790056625379612194552647092205146267283671812431600675297145434673789164067117873102750265019512131278225839229001163853090731050149584923463176914598197902833490083711782140499736759674383255771542332526944711366199364877378831413087532714327046727006211218147031081104601522683951389271774242805739014606417125038881100033412039974474124622070769932118837663688518078790301808070649348347571249765263429995966144564101670303617687794444289418120575323445503849086200795390252042744950538975383822303780114386593766713043137222628863422389606451596131077892229155597746491013518507603521924602183091364412255627630138006308280383018391872468013931121789202131466268278918009499732430964962673400623333075744518714059267919807378574276649856685164863086268088925590826468096467301349978237382522140079851005940380255999140857755602352418882283451651683096099847999149965574472265891675692672543354519333298206651840982346245512813359226111302175865411699110890256108113730075338211816487825030118222490055819632862293478993439855556967259148859965493284703578660290982955660925648877943234654549512150061031144892700529058211216051146360461333703055550347510010728141205804884128476415415736221063347293043407042507622500558353360569774201145244497188191462538166984139626105323515799061481959798532622271865593984369802405274833612945279647104659374953639558597525466692567991959667594666948401338043009377232030441010580695128573846447396657114537291710444002162942577309253022400395831963004698393562920794401368594904270682829259775113300715426874059818847286932665733914148689036375087351991297893787248629322518967098825030324320352818241689765128908375408071077728984852582459238771957533417153173300760351579940117925204004454608735429303373489329242821666917355855006405726388497278623985169294351511493338923370372356222377833285466322881341757238790728907753860)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [51628672045519331568547702146894413485945731822619436935688237,2436554964677522463775326416942,2337507665930563710560560656436,2387033736033464457321937743925,31436512846421143695414,28383162620341114008214326767714235028350420501719327434876877958087487544,51629088884311197372106369108624497541958183210983564640137273,51629088935201780510196406897665456180763695167667877735968826,51629088899283916271152136779891697731928323676603679559790651,51629088917242848390674271838778576956346009422135778647879740,422939670867228333916806082835008631069626625948676303298090643517,37339507038185021812798,37339507038180726321215,37339525052583531098176,31436620998791220080705,264782354121709476276449346,247857392611126455057887299,259946208121448173377925188,51629137924163754977221059155939081910399274064310319776575557,422939670744652637717550315223997958177425618059881603084236140614,461828407164722774384029767,305890554174958949322240072,425564321925098646422990921,28383230043253885621151780591705554718941811014884606264479918931586625610,3464734948785668812152843285557086517909084749623661729902579277934667,3464721783945201766978849215059803076680283665693396639318708816490572,123631348164453181234062664049096273998,10304672454427731124352693495115856,10142413177599551355144972179091537,30994017786378045936772819428782162,232513542619161859924080350711140245825047227941486810450280173150909065474131,9817716331555491848114816317960276,22798626846204369433636498041352277,84415795567515961472821514555293184086,680645826567266807663659079811692598669399,658855790409771905004532527396740156862552,13471207395533743128375532759613113785960149081,33797804233626825142363,37635591797640520970332,28383000808003156729031678369979567772535913798779533098187092052702802014,1904750941136173956499472622678232871816079089403336280788210857097192370776256608,81853548186593037870064481060550849173017295073377,295005499630151183516184674,31879811224315297181795,1372184677047283867656652486919145144266852,2545513032424336043826134102117,3723985993964926137242087633006,232513542619170092670764379270010975768715744986058709952065321978422722080887,2476177510334555939558418133293,290163449374439498061230382,422939670205163316748236559259038972953404157581366760354471621042,422941679662419220615216170306110276648108346878073727784796336565,422939670205163319306488856363981651268147261395184315713616490940,28383135660398665192555322823399009084790547853753861395984239135267533246,18499726687010459338112428028015041,28383405259861118339452548289494258137450239043040395300896079960735625681,19554233678300153738653375117046226,28383135660396857387261519597234930425614619578122527072463204934692942292,28383405299359655614458101185441016769597330419465826515476083582069256670,232516303964806768880033320603646061239228084721559657415631273009622111105521,1904778086202034357266957881038227367183824477786120432887741067559822727683387903]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 17796881896212962706066314711029785352927328940148428837385913461961257507870095738787344191762545028055258435498825283879012163800676359302650378711605363360184944275903642145749213317386713335622631829668835337360661129643776649648945280333717778109346426547674032816992626330574792488742762017833529279918348330418941910982288337375473712363412527574675623573833832096245798778687966206731940857543268365053225530622156662492829696401271641532213693894482732933357004771391087997359035460968282466243431437141096197993695213607120632934502592708838807592444039382227470542011935921819635846178187089798926162909407312253870390566551065540332046615484887245113296100502966393485143367072628058837340300195744100503652169103006385641709999413421053003854397368424645587567077701217120759843939758943704236644345093357154807779327307284618949575921412544870233236121609893536564187709607075432398295109619317480303083209213354594004709719815302014291370025418257829425052971555392352272798463366638675310327075977448070593730902624784497243303782144574257166803885732499755645420084419992035116737496005267338704007894183487259812831536234321549107792386695739593808344231657861665806566085776699276818210588069706343628610712242885328630739107476287106410668910701485635331749456157394971734295496703845711631046148587739129668808474701099227664026436767505546945201229385488989141555929465611263364427357289600441605579482797762689388465973789097163054444703624869501359731446262537466326481043152625055121839160277050900390948812412670782276947266368766902981570974773904079317640440625719658362867102964584753830379008382204196526120787465438583349171562006405929584248982893054904028051303753280774241370069152891492877601046958644801699482475231540544281244578064889252258482899829308692224892497582820146826088400533083471184141876423437667595911860008089499092525225738988585222109850167762109605283933489296928848462641032142215184862774561562978175461483486700147158475702400540639166496975832007021983457477457878494926729147569990340507601707152801096101625407923367491819371311968543451907929456836702414335834870556321504560521753973661635477699186040777260966000538539865038646877123195206795547632410118197628638676223291237229231443978805065804580629728258397523053690882226649553424651508772691852769040558632161722964333389105886166386542591993168115097014202341191942818506718319679199295013965496942919010614627939092675327227020285920442254852553772644795281609470666008364213127357764545965692065301604358741248381431898080929933722099032832214057881135322413554804640950943118089078156848846444925349679221184924957050057357989204403019756229165612624495989556046259092718886929717482647608015320957472196870929691031697061702626202680320018151399308975234856787033318723081576944814156496363183988553946844624283833197730862841369924828708663545755704080722849997330241217337874209996517880224574437005078577626850264449824136688184659075576074919393537885357533349629809693852020313317867484990769736728880733212586033304465469034889107938552540047115818204399944)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [20690415101969077589014306567631395,276871759891869938404864621,3109852884902137712962876289649,3464767861488457452918113553167206700886985721815308712099672153698958,291384920349360462299771569,422945496140238414564235190803234536745495953735023692378549400275,6302292200999905418578335035687383805656543692270791963367,249913362983719222503246424401524437738,1285060426521840917223159052494453521691376,51628696565457486120146846879117429974111910059416687585047281,276871759909884330202280690,226095842198148417166553844,295005499630151179220660983,15416493386689754300513593473184507,166168672528053819742415013560416154365,301050276302181319259108096,2386991415660262021921964733185,2545513033014703918377827087106,422940675326105637593408559477756879271965188756053199619697718020,37634672962157171815181,232515751609401351747521114415973408123135388231994350329514550719170215195416,28383405259861118290412692809376496090270747747268315995051927820846805786,1904766324411659961560166996602512247166431710397784998264883307540113980220814109,2525627403647438611418224440094,270830672514492581113639712,308303683483742931675689763,31288920815652421907236,2179031993956508213441542370085,3464772799810228976427558358295450761511576035840133314503152963466022,304684726615631593969070887,3723878398533872699523302994728,302259497341767516307960617,11374741344233143026665970424520516869722551084,256317658658102358176052013,20852803126980523401078909984092976,1350403942564537838235371818387785034740529,28383270460127782635293435185710398679950342435787507707452264840409953074,297423793991242609478185779,14848516575009353262863915649741623,310731571556891150349906744,396614410459459433606683366254376899221228367941088296915616707395,3723878398533656513543022621508,31583672463447324013381,51227158255715912793182352327434671465910306841833085221221221,28383418767814457288529559147580756203360957750266215385923962345548985291,166173459780906356629642006788687606732,232516966545936034107756754168753918738003675141570435770098167041227357991911,232516966545936034107756766142106350196711740635665730770927743188596603794429,1361292982525135343816984098966796717667327]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 16711920254307631170773602193273810494122687777925875032235873377503834938598291391986194640816099802460298377934371724312957555370487476082117986385288887580333906246668522716124914072825336220533086931304558104661654405552394345663689280039990645178178604243068346531217034867441556262814187693709689576589848519377557217698366407851300355012402487692340757704554530038635990748837826527765728291727519187449205956913594462219460026642761439260282564846618332351467020805973192166690174120228540014320237638276740571518699321896692340417202510436608523020118195955550663041944033068777638590394335188364297525249841377342688856519371715046714563418101913875606469098074709535206069134716202120155829288727869784307601902287970019303604105156992438460043815739617711624866207894049004468861196458690650192242722299220398947418048714980270006890953301622721667936017101337087624825511777346321894180593264371715462695955622940607607998951604430727478418602993852897547799233993688459776861359633010335047441615980323709196445362332176908887377637487470130048245182862973136909778298259363467282378029403269451697474891517161646220345648290141436622454219276879893844776944198493397182312350157192419347734914548731041933849027294931852148272225405975358507460255796308624353360678971788878002813400951970751277494776211699046780160482879914548969910069506431696913704638348405077045243969864754435120196734442407937622496625536078338938447485605073689047720782571971211248389020410329597479835808412519135029895946277420945733094662436106414029400003012988113217367511206892889471928938576714476178350498286718056015965328708866398517116380839593079717516017681515968018059098721219881578102763272693739597342238382786225772142925544343700032194278868191426039562363446133078349711665877890357326946719622628940287644185584016933450577784206018666525280185654039796911127900720464788056286901092475130540317289173785292765719993933649131024407527786572063596319270441677992400466963648945152033599797141727880020713419975604002768299308922049553266116832213711587337582595850681650690735616681232609324685452859510243381305241225384917065224846311023103676199958778817508548869946233212048853599756532990788305242706724528113180862614547422097255757987516120666517310981838713049702651464175286231872024851810164221688273425297877837909789964166915227648734574716457133912593519784360820209166149035757648269908889516133012069965586259184195279197546638740017770083442819861378489503701535263051511312110195760527865038924737217029086131683518801092681882175036499597140420404048150773199061766947357848056351363528591533210992994580506914233551988569480032575228544572210894498862183279465692136960658608978532805136610761320654960997212993823746879629362848548519182273430593290710376984641492195066342140295189906955661516037855514602745843987767657401783535027033807751751871448884885398000296184501536054668620397344700093445701492345021077517523841429296479682048109088868511085200217442273145)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [207956492793932798521291869,1361292982525184873510027553890273642755299,51629137924163754798804209862397814696425530100984486328317156,28383418780978493747099207484820515103682738391467044756008730201483523349,2456354751309061566943063717145,11062481905475316568261130155575482857850418458,3343434938253510741602673991875506383300765046832655205365678723970333,3343434938253510717655969173537801251745860755304565434821726950044959,425574947808184233476797729,15091905497508057165963440762467619,114733454310287781233566183637665365503833002554661,1399410589795486788273903433110456326141242,51226643172587348779285570749007900634247000170817578127603026,270826835195344703128057172,3464757985848931864620738178769347231270417659133108233693748704195943,822202625213125940523849589060863106102632,265995117098340190312314217,1904778988066601611126088286820599609322561434883119696310148932383277892580029938,368630386637167942956536428503213390067753063568333479877796705791]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 96296694821141890568560777057234862449043724964151256805410368610020753578592050749737984133004228543691698357352087952296696461228515824512134518228920080312738076523437868092395018284798973558653408851186520512905942512811702045741604700001254372826190799267128813691959275759089915825167972942460566888326476189578333143786406412360758605846294356296282495343199849718240001172449023721014015365561043156374690459823501728970060216506719072799579617697261280782008355204488057631756575192838075260059537990658415673181873683461691649854974271034377724037626503843426623593838029410643810479467484259524517371158226502680306567492819084170546221499392896539672526416273549305497486342367347212587228093121648724296854291383747293224547679141910803018096771131336221811649152283179489609583841074512785542468004909048936682423966708893014430034584304472145030856360280414835750787550545606982320461156084611794693925901905415975480286451145306712455623923528265163651409397775319178110676118739458777984362852156357414727241324944607451515222166957136728629501159740993617030144028462523188827601521408108474096005065040608962565508783376251690549420645291491178684886024696744527981429432190117701615545072983748660416391712764110718531858340359134887230621873233508758282642587817078476382223678924996311526008084964657540871327064602881737585478737464502599531587166561643213164140707473381045173482389400274467559497550253888798328184853881028829479123255602760704988929156820722352899134491800064919389813773034463574738484877655581030946888134033824204465068354249920791578588452804046514146845973573114719931343809932196869816919439586905936611465799527420305789462533251401442876924811288447354954260186231137707411880841283180076577983211567470081531953910137995484293712183315110778082762556932517645999775215072679459925003492587966527582787345000770160811358085169942117050032495032229908150816480122057837321488199563600176222007763653748376081822208916302164490207051457545050012489548320970904303359962180004868554962389990543688357703929142586119633177447348963632985691277743649962353020626488390876641175789596866447329909266946040398914934274932195199210842079833956144153052085580071876439839859152108228851764410625862067971304659362903376282932898469557409079462882344752848381444422867243514067618721251677392072362436723926978315250253050482199114634043534046118025285164859098473466331544713231324830439592535324670097200812786382985290014018169025408745987464356579440180637919693255643140153596568015714628256573699812944886441145791005523773728926542995569707419775849357663239600762644795834934136315834551848561241467099562423330437066981481108921471205969912473668262794160009516377325034021962390375806286779342270761044193410233510975143346678660890858362443349838060412598492269619388761328)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [422945897874749479311804087182791091876301806126672093801196959505,2357267557714295065875093501720,3464772795390511719820466927110133510349824902529261675200274880149347,379619974628471217819826020,232516966707695718529838294363594683892896667717171073800304925500439171839896,20203399548307973240181484803602333,1904778990717357554806792848267591550964780724844862462132572123847585091931748351]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 519888786885116008468060492520952091630106939247303276956956533395951397938459114591828348721347446407800927425979061042655307772856428801546771769397568909814296007851626021394188200077202823449486205184173070650719199568171652580291332818194593767691497559656621315777330179061951897134613037185290864676706236922161294561129093623410514953458572411926378961570206869260132766775844832640977533385378588435258492940857936260340013395347248143939075203370210032283498042182367121765912457675072321154589947717446614477688729808666767561444215796947261050193821158514263831237580236093991044465918848488076867671726165839112381785879563921467535739495629427709512018795984834900895696170286995853963468570651564214009969801477218578991414891624323848094024985196738201778249237126793754227397064457207407145518771505452918546439317893838099268960745406493700781594922000419482945026574469255103879460506778526605306882816437346022823600554426976044680494251950838377696936704326442313700169789032135525023346025087045200070640657100653977069655753220027187678407108333077486289479552076532828986097068734987976900407748305699322556864877921917603099071022849470016047814231636166674236587857627392694530113497744013282461015389787300059531310468033661569577037198659495142592005969803948569570946000618896630123911006828622492386810134625004097171927242426733437619595718098359345088383428283433870617002366101775927751459476190975731864231308858595633407456806098037777362950696368931618714508812255640233714484072552300330643775099156922744079428617133343010629550122720958790449145717653202286988690190095756738580043321491507599403234388328435022937377006768242707764544323835458241355334748039018477620524981771755462481818943258694696571341197689060999338970764075098164255042049308819497299381430765685044175367773772667518791861054256398288749979627842971244761239814145570074053532364982521639455058796276477493748033312504202150540257442973335711899751018730420987668981929177361670975856806328910411859094876640454057497717343498262161007066859316551138459981025971847479425318517133445412996960958929636337144187170660184005230527784126358379294986068425217419928855621944791291660994476826477987937259522236981521126022703787654710547394298603464267023159341040126653195678622839263284322310137626333278187716672695679239553077956499199364700875200557496124205677391686550608914025126570050567509381332817570113814413538175360855421623598815440178509602495045833325155517493770860953218160581540973177860039779771088292210077017584839874040299091874238369274851113250401952020447677474583340884285720666983917953554288681514862863252389450336114645685111957002969394322603088783138092359386050125777444665873622320272308697580360)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [51629137924163754798804209861180513582587847099520329324574805,3464772797399405032331802018406841419071016639860646240116955703195734,3464772795389947746495650666215485578186989887010710068857784069568602,2047347418577496177410013833326671870900316,2476164204180808097878546823261,3723878398533656460770491021406,1017791214227927064858658581561290757905919002899265635,19229834001948184766542715505784934,85080734143412216007620714575462938727,232516966316774846552463963640606758350981939813228139519039949319772304619636,422945897874749480773394856715758084924537446389726532915892107383,19554303001731214255016497054398584,2357267558304716979222925654138,33945342142024709749112,32026880723170248702329,163512407106055497607063043837954636155,232516966694255243734445340110777359539314160008751989736743221164918363699609,34535710009978527070681,287133693977018812929364451867711912411,3464772798805598438656235172195633229448494775523893559888061578230260,15603949493767832415450652443770249282521165355428493734156269907646851243729126046207]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 1339879608840116155828550956018342782217939346274542422190897366551102469380569251232329881426553989432539742923127834443319792600946364836386956476247587892671208366710007717997932047208956001636690885971877350478705753004351564286797108547835857114577721693061168463273111662863223063445706431212531179841056672196477423409952124118338524727021777658084474347653508871891728860276226616593490835951812549249916834904435847367304470817571596253971163702348891845524759575240796139109117652901371517849100922734710892809506009434906418386109121330057520024858156255681645650597652298511596594545171710500321198848448057752989300131589992103444310975489674420697954735758284798949684703719550871195278481805491259081635655675240303235600141587821646699061625464804636057729107300016792186314462764648399381171150484093068619670504890858567502618854471086602172977966068611736695230931026774504904938601934411601002368022842281522765336962991676550030380159143583117932873293057515309759219588487020891005846896624943471352193354706723183118428230233327983152453199846312494826229023636287574981544292256700915458757334798968217645978805332760926695944407581890590645663974886934690033877426384502294381917199375401028566292976004989367278433333114225100260310429922079526403125407848229369457371152568869967590071328783802635007544585605274841429534747539711057376510028812109153085042193525248119149108197213130237266085997341764219900231424194062123218906708517980916235797177503584441974538639545069480429569732293656533901476541657876886084398936836529145091753715197266744214564974409702472350068471487454085577241151950244670887737638811524543530130178680411715761064098405232019946400765755955620389956631569222490732867245953482532681494113813459484557084045361348169020714239307895545024831438787929034381812379351235354659131065890060321892252079192475203435629632821304683984126731450105027657615031879310480499761396580687346061016207693966987348034949703567994097607229705641741309204334226846772681625585643533830192606272969693511229321932726524621878750353612887031381283288098477024616212357119176807579145667813142263763328992755083567305151957860768073309529934274038790523879126825441156462963492974568183707120925717314557555091266502390843513157221012703783228728806144059777741702515561716501589974603566622446609689952097379039190474363516331100920762127172685803954395436937935585177733348785809939264142434403549642029751471796164341500844974788489265336309604599505232590588284523600419620587409960717625972065590741964716554462172909453900693110452121435600798794292245473709418959211137914531451828127274556031135265847932190169068866520846120818624776572804166391770248656712404611648411441644114938674324155541082129620408300372589513542318594864611979503319485225855312715485875362674009331000192270541637594559162905273826341620291888287822562854282)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [422945898291699028156278707543410879893771293006454182337259125252,422945898291684050687276311214931427376988934207752160851211991877,270824769051853881242336076,3464772798805819118014119860191241483718389667251889821646366998150021,422945898291725966554457990745999210212607919535072480485891259305,422945898291684062014137029764802744610163070089262150674035915690,19797890041791246993900453969017771,422944090486405224931229551793335380379688746861153103166789958572,1017791214228106744583190388724490879445228463275686829,3723878399419406447471489760180,1742360043926778096590466979967491650862006,17039076246625870066642097822874551,1862087915222774184018051185596,37634745028551598259134,227305653569562776970378175,15603719728785670961591075639260593418060080108356751373369186229975501371192458394582,162183666115914681584691928581572017125,2080055731869835063316161260031733299723238,25962752060549764190501018893532135,232513542834856248026198779458725738497246569918105237844900211721940120157162,3464721782539130987233160731461010904727837220131724423124680843770871,21238803784839159840677812514694997636552284325039525464627176972061347323353904927769094497733961620434071756754352920837119]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 1341577544554148473761333183871010352314315912075807244610929518631271074011897071764230422987530342034391895273213956749106093726466103960740889541709232914361663940417932869847528446403594109480566810001591416177031341172963112839771082447036875631522703113109013580671854820258180092231099995158623549830606091220780239398905092587788997229124264327453162117355463484500583511777159535648399399615659325404629902214001940067362434372800109431030485784473970789521994088092732555388854935654053970687490084572291133759869554206493499785473317890069082280728015792734004254671665812757326526242888114029356854429736697622149009026455432394021989778236340559228891779986178165471016971712385644528819029185336465243347419080077042463095901117918885261424664664657612236124180276924665650815577408559613218978665782761796611090509178458396332954747720277384329690973232387713106420794405970704810810540857373020426115897998281863565037485103480040415492465726751041788480245707457274606156987726755783974508383260784546927084226342967381115080462193531080842659321759276422571344998616249221804071771435571831210588135143447236269875625629331233359543094256806089411897652159505066862305012234784783740423385140822195521703206899631880712530908899463021521705789626608135899969618444152879878412627219122457261079573442307449272759972707817401446434082222169013043305250926192244601884973237640538303061478582461407401525050176341430232742076413717183913817990014766806587233121615313979427150866046841469418844893761285527137014338446134236147302218800361323220147945287376842821862018775137761227038003758620361277707369410509462733955162163302496085300775341427554189409281418778916808365396854417363179406260250010564139836609786874532945063546343226892618903273921671495980036487600231495712806610727829444241299156065602274127809538278663660684507170684100108530598264789702281019339943741937121796123055818440371681736421314521401598434512912832857434499768042546582399096540654001351714977490057331056021286195206595307935364809677443456531765145297092043214154120792478146399013657618143672294122319518700060885629105452781134247194779537491335445373258804045746752044751993660368331789726135547039587756530335155526233326586273079079108435405190994545012852903637048612290578444871614548362588759219607596739862764822651573789974592776115677519883102671139139184964272463864599762453288639720299255057771181455676145203840504188565850866756158806600158836846313794288705786187331849349213868208750668497212290989971069006393462168805118008858496401961897949938802652035096642582047450848758476566135493089341588090643444862107840964819959124562083654795118063824574954113012096941285364870992612678888055714525637370116563429330066844462987570915836123520264878556217823813361308431811441984646434791505472914574234529007441055817001989467863568240410071520118548)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [51628377710591225545876422521160573600911165795639246235516180,3109856503562993133414639058198,422939670205163319671819653293347418938670315860136568223465094426,51628377710591225545876422521485181343072967609357893939117520,2786653350827102468821209059928775816801294436919675471898164153664376013011074527,232515751609366795348323821043532150679804928880750795949986331722585468091872,127825671862579503527065027598849649931858857645513313494550382433603982052749453711064561,102811498421926505158390910098989889954669606130615351423186498579490063702689128852030743018989633023]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 1034157116837310070835404299455139383643656957982255775296757006046790622815302845791759136473919018196931510953244964768164301810265087118255014147643919844721494384860263162408090605553925989681353982669399068625889032085648164370460486736225453599263538012671946419781046033453270696948308299062694524744008011083429650064029720465839837810203507416174880612613264555206744745823627151642520046724813227159941489841177764998912134338834694259271602168991117373353115386101359546107909125707670301106238575922335115266060515531942600212012048533229937731169728485922224905437752629022632742131867187157975750508714894707402690734418881555534839604068494427495703350086926503707470180298506326041941766075024559156764410780193624765292274700955333664160602097728953799634654916402503476378963364373775417685098526091860407114353628314961112857280293082271466789948597145079779678038952601913380148556622152115364866627328118660852630680194780047570326517480757979250822774163935674739810438943241261936983343949867702294491089448089629032466739349249720010274543509160684232129901962547969617198745420696935101141295287657880938694690540822801222697601283282655314121735258422594225042438068221941542864184633557106460289952267431266977605757159965817739277593877260408890080035902552198505696259846005955065092144834293268810746091462093894824266652510750362467287810999708738335840688885511346431832023945240356099135238608193698713305790569006001165562913526665948358248718533946629776530339412093237365337405379029542098142159759141000568262243334034112077664250033983766621677698254673474670173310661479164327555696407253317523733687076543160818901053811970435518701376491284723141889055679330449662510129270409351386344114770826818190135873860822808772979997642271087233337639978435498565018509254285463082032925616367014306908690435544707409936838113740206515866321259916991992107813271806930471565178948619011089035822808903063739758246579555293467292741043203329277099456735149629196812334772046761209702502314384812451635467506831822884888468120741299290197945676336940238965371687676143274828837350810503374366918658146157820629668732652244665790698084398896820847074662930475085680447901597964271684951074210737431801262213812696901331283148353318424666884378568111580307261790087471794433011595026785106679692055337130742091039571232245984799562666530312363441966127490483829668655142422933899751785456575549193279038647097619998696275844001470615923343294426686992873084349317611145093158319415767444740151355308308535147441719507015424381937932422524225356658509925881826007102745032852073339285664687853613317689713356895193854011289725572407710917909802043792968050601293984064889698281536394409511687157445779983942520322182734750773219803764761288531416)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [127825671862579503527024577803209717142950020469239164067263750617595304023267417893584387,10304702164988673973479291074100875,84415795567515961472821507958223421068,769322778442371266251524049829151860872611126108372622,3464772801015604143134239033675101187980361722800477926957561729138319,2525623776427347999349089091218,257528799168047884085935763,6302379016025868685443374773333371006002348538858151231125,769322778442371256279393325270852712878236951443128032,37634745028553745448673,51629137924163754977221048520086765721096398091486770303483618,25962752094404409668349484321455843,769322778442371257611542077227198686997865234286132964,51629088884306447090360730430699164154792688438821720905629413,422945897874749480773394960173561005093138784469956549143589437158,6302292201000173103759918329404717040546573222048307232487,232513542619170093474405040902640854777974062816272944601331744662673109073642,1862087914927247936883016482540,6302379018583496550772454880189819463255843823256033181421,3723874771756197669655498506070,769322778442371256279393325287779592958347214318354299,422945897874749481138948786356910721099223109223195928766203182972,51628500406018754589039126142677240129388097185010199544348541,51628377710593418066001266908140147586578103896525678643658622,51628377710591225545860094287381107865757631057694658350956415,51628377710591225545838310897039073342481923106891847940587392,3464741530803358646574005431904748277834302822825816334643095900405633,3464741530803358646574005699546362421103379714000788320890007789125506,3464741530803358646574005699546357767426190613746919568736883720470403,3464739885298801331356101618818404249952157220709007532854596934188932,3464721778320820520382588659085999323541265864646873540688597503328133,3464741530803358646574005699513690660201780521254435606423433972170630,51628794645162600839678147555937974126450924212468316447326087,51628377710591225545838314886670172019180102179011964905078664,51628377710591225367465021734877592764302712863945582885879689,51628794684087141150864209030695886899433605138510201414893450,51628794645162600839678155532279504496921441815660146191122315,51628794645162600839678159519963491851669060527081327032156044,51628647525590677892786383155662289076933917464011818641801101,51628696565447985422758550832389365214809460446428756131594126,51628696565447985422725878406954897768019777961754441179611023,51628696565447985422758545514179307860512261924067890927910800,51628794684085313426389227857884452915035415424097894271958929,51628794684089333403320205385073192426682679563039685313707922,51629088884306447357980577799868579856701037270507754944872339,3464772795389947749490268457852158146829758992675620379694226301927316,6302379014198144210462201961899386607812634126551008296853,6302292201000173081980517618468870463017694539354861354902,6302292205750187207761191252346061759473497426058231562135,6302292200999905331454084104853750965616149227259483275160,51628377710592687136733077079330201563973323105042390896754585,51628377710592687136711293690935278362648175514938516609843098,51628377710591225278262039611527104413243966869545076581613467,6302379020410373597436083527944425504151197597825948860316,6302292200999905331456743209882428114215410407692085116829,51628377749505533605979681399297611460235031030571751864942494,6302379018218121141439729150638898255076773068342050045855,51628377710591225010620426132304117945624684563331171797057440,51628500406018754588952012527517484097825600381700606601871265,3464741530803358643580850569332791672538876791989570933528192609042338,659898955863514214128617805158165661915949658771307828180819263397,3464749760737336968683708449657769036201231721138466853269632801718182,3464744824223934826061575683471467462714364934727320598030835398885287,3464721778320796000454665332637365437285692739892010425841696017104809,28383162620341114008214327863974294720308146241582185711766726686182096810,28383162620341114032734253959353032228685997723783152480895716652011634603,3464721783945201766978848858204317775617065104847117632760768126402476,3464739885298801325369425358468495036524308358471631528746049791213486,3464730012271776169178659321916476169832556836312663251441408929578927,51628500406018754589006457706224834251979740318889689515704240,28383000808003157195009108613307678516497366300487454257079233831787970481,422940675326105639054999448784797114185870612993957229423305310130,28383230020210393281750345167453335020146419619766104053558698446922071987,51629088884306447090360738406391657417946352588447238608273332,51628377710591591010537736702822877076479599167742740609777589,3464721780932192933993242805290441015022555818168951220335699441893303,3464725075757785431520429019635521581163091949215500604010650831568824,422943889202194157401104358904295294645969956469453700275159056313,3464749760737336968684073825072546280775073318737340098092923137966010,28383000829396524539792573714793552640424398486802382773701030427273084859,422944893538471819270026572630603007872596532846324814520681119676,3464771149885390413316256481217352053987389704533426279098208255623101,51628377710591225545860088970144606172435712715683261209001918,422942884865916493705037391558690948568674629596437173550824964031,232514868320686796441338143701833999652383864495772788202358458605079570038720,51628377710591225545832866380790931095358642747088719752085442,422939670720108760532089939346822699431485335484131846658666151875,3464741530803358631607498137825088929681347900824936206819078779584452,3464754694839817213229553273725788905162633110762554584013531002060741,28383162620341114008214326767580397885399470651788113626143361536959070150,3464749760737336968682246858790234750780416054061087691411457450065863,3464741530803358631607498271591426561560810728923575328479262066753480,3464741531808479657744731236948224052832123292406125204323154820743113,3464741531808479573927246559160083769474885559368288092597644350603210,232513542619161859924080350720275880063445984020780182910761963540557845118923,3464749759331266179957457334000556027987774134330381338898169766756300,422941679662419220615216170299463649534815661290688490427437170637,422945897874749480773394943840007392888092538227975392418715287502,3464744821812473294972400716019327813506359938897548353251445499117519,3464721778320796003449648276626900804253255743739862180827196925296592,422943085733172027905966587923249124064668695367956808878741405649,422940675326105639420374858117523249384983894206436463282314166226,3169277630613869799247730163668,422945697007493946938019546433549501138767596260285012271292104690,645089414847623359749223082515152509504479920578500154509277151219,653316937634229389959997928427939262029393599906668053826020196340,666480974092799038297237681888398390627428062218874103202300444661,640152901175659741622758174967480782547704288368736825388722700278,646734919404944565791378051697710184567635231831271144842117136375,194973537611273941077618611284656175797190021284513550756429652736461147351858308937826297,28383000808003156729013714687310582184004465179488644890625315291321745402,28383000808003156729013714687310647527525213930293088717033582095363883003,78746266460891523406887583314837982530930993652246390871310332,28383000808003156729013714686418454367429758311915709948674317389811302397,28383000808003156729034671525332821485638742248457145411415872244022034431]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 70462042012390729473160315297731334225575775263683644635028607824676098642801679103430668643504010843149609979534744825497327121947949566734469295017180660041683853348624870518505380162964437622993960922694190429363653889792694636733763821802394654915194760794455454903664603534492810225079141152398868429600139413077512891893978808231473921335086663972887872922761593264296056798276581361452424379648358308988331941425031477944139791586091388203721928091507281872777051055590666609593394590005054985311617960135563887801500214550322856918618792151968978759197748708706288675991100799081723743573340432172455012325589185875328157914360114867728311694779076715122417664494627010118584070268867193520647411001571663782643493300984247129511310541927931384470490188295995097752780896217518174211215554397596390408831763585634415554560543233640226478830872700846729704763758460367242994042613124593682543636264417381839511373994803071417783659490679690582752510794796363912479553785865087306741461017520258531941928317572016516555594032917951845265694286282923577512522852848660773760533288420817979091391076354892777605202108308072634583805254734462353660667976450765841781342062701053069902873670882776280804066470322737549494754990058236884074255668999412206103791048732254391939255386301865174172637208008250754325404879103605423682564238080375963532102539421424778839525508925867921404893325116970055559666265161281183598965201879832747220389722869611570175027134682662735886475460518517042988770614464469612607448430877059652789873014398812763362504451703568974732702294056462452594085695283418219552399902057691677689898867615377004272166198822224491973289418111257960047635359702560873121951204908942614065151340528889960811031076941873618269746375152026662691002136005774111488963922812846842069985883171303594914387244238865055924031617921143721034777042133483763374659031658830229715484927886786983416095358579924743642987492404079714861988683809214711890060666167032715606633697491555880461376627511727627264177919020084566182277887464991617804374702941954145508913389054649845197872347073555290421487658789868320849659243567742556949284989789206930215017978620047609491931529700550189713216637020461957923905294988715886620603233814396547243540996775852667376072727386056352320496796789148488554846695251415496486394004021033337362937192807751513616456134044257935450341448567475614991744751684913671296176669415584211321579205198178731049054997072609395632122867033260695796921845592210228583689214193236773362624008585504233664115610996663213195406111835304801658842357401690432549628528054294593712075877933661687248544796871453106684629443507664804754190905670656174616136212280196642386347408891909932810621185996888245495626229107145688233212021852897230555484714666146534663839762295018036301777139809702899429420513825090377192706291329119787133905926399053503180877645820230777463820205104483321188307950861560947207496522194119265481452075021354934707834145529203329729181561654167713589851318104917666175622177981642693402340623457515630043092909636525348987338074836884904797724042744273357725337787764420226724607017615583895446570847358839145930633636102246677215734244027912051966244129404242348537038180053377959178379011677422119529817778714161465103382510372809598271882476186049842204814850583814317045241100000260933112)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [232513542619161859924227497230962783028501470090408323970098508028886148595713,28383000808003156729013714687533676765557371036857057136718842447426109442,156175099952382793173841664660509362201140157101126736774824057198767175944837589612969987,1904750941136173956499472671730066089806766920419972469575651421401517216165150725,2416734624242149630103517413385,3464767858876275770904171814287378056575837060151752398525986279145485,9817686620994548998988218738982926,422945697007493946938019546415604517458290654682000365194104815632,51628377770457621078755491676148999546614113779879878125830162,3464721778320697842897181968682186741141887830404509042303144347713556,3464721782338263710746506106618482799045643600848721962599509444673617,3464749760938204260135773528673636872231764126129730237702975089688658,28383405279615208772007981117684079350792069445979375530379340478059266137,51629113491048298603462400112652663964366214195532089447563354,422945697007493946936948941864691826766276460820496168100048027740,3464721783945201769972003854629752880533157539678683402795518570414176,2179031993513732310275813949537,232513542619161859924080350718447664770605335630850491626718360448405325627491,28383108700447779633374950741192100374803690867074493552532856866239037542,2139382857244862179753859858535,422941679662461124789983174416917151454527339484368790651080163432,3464754694839817216222708626979477417029781755707565756365350709903465,85080734083975371739830841334800859242,302267762221753456221339765,308303683645916501410693238,284125610047548080298377335,3464728366767562189831495046076254535275125500248723330302830657290361,2109703731620454446423601922172,3464721778320697842898643871749261445313679264178861174952088394580093,19960010633063415109118804873724030,28383000808003960835703666317626342647407013343787259816079184425378529408,28383418749713907158011260653251609777919026371157186710952692998766215303,301058836456188620181389448,1904750941136173956499271755422700497808558110101097899004974811398746533648023696,28383230020212201087035168196851544343049253933183435021015868537755189396,28383000808004161801074830074806624228020872526908399519818429685618852019,422945897874749481138948786348270739235570766775021155216482681013,3464721783945201769972003988450554966629720950063669167140924904325302,10304662544862787635142154567598304,28383000808003156729031678369979567772535670330628872913758008950907519211,15603719709787537375228867346051901335634908450652519444456764267368981267312704110892,212686864563107391414068152513990541636,51628377710591224698366429899074407385349409143868223835226538,51628377710592321761225709797576137357357570846712003325477296,3783299521305122719464814526898,51628377710591225545821977344724942510869388032867747148743093,51628524925955447460551418251951028846941805976660087042621880,422940675326105637593408521360813979470096161567320722210676425146,422939670205163319671685892402228063966435383052351808754408112571,6302361055265801680875157768788746832944162110836860404157,28383000808003156729028683752723257923611353886933599014741252585292710335,28383270460127782635293435185353575864413012487759994469288851135519408578,51628623005671524557481645677323955283848020040170454773547459,232515751609366795348421906745554088037233117057264924549292400792288904495562,28383391796349258898706336795708881167487400974411024727615176821659976139,51628377710591225545838310898093758641871809968937105007460813,28383270460127782635293435185977969501402126094551600576431019991040410062,51629088896290760917898436966665828786082613898088100450419151,422939670744652637717238017678932597405984494997370291562914660816,682494963001390005372402645990304674902917785712345553,4610306373846221490875009829282937825790167713438516396499,45802344558774873155886886882244434332613978245192567290085847,8578235628734778355772118711560053977477054324200565966980925268571571781509791489699292646228479]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 15245082246595968605071554204685563542666989036319790926941372760386675369102844789735573097475921691046406417511975801534757067170203966264061162710027761052711949916977403454935888221472444376342726630716186684172757882810064642768979567105323267847425414018005331237226543905347159101533556390618613286511251317899310275787891617624578407922737178500612335688467106398840112090992352383904261714779507824165974175673377460722944304908029944299221920254896463958316017407389426328030232169424764783688476826638126438944061940318060325218770663732186015811085978447794651048037308690318079818731727706700012512232444574672852396589173562518839579105171611567206445858552125002264684972811941712828794983579134774471773165548528009196170484325316010340146397911766079586726300400216993989130694467962994918221399697887238167336558355861972991107847326515570779832258707338692140253566379629278035515216853253889248634461495156775234533036433530761633264576618609021936742880611375557826306964784655983859149943798162905752022248417461707733883437126371190506780230928025282492863904372659229493599183511779197450952556205655702197969360325970615399993415291032317368078491554620870428585232017277328534728335631130736842332422231875436609598193401366762350730116730159631023813537301450799708119215036793421668648372392141159767377673811384048823982656855837685507405613984079041273004592628961802714189020085699943812369092856417498014383767495265544201255302146071035508662910107850367259948823230881331497234835311746667136749388608006021488865939281959536277387147149893691537988757518363155779839357287065819269331217648659459955080583155871115702918605752255833067880736063807111048616071577086248143217716800034921301361073708684351389885198425125626885860170935249522146541816219700068622351940188988820661062302697793443870798839646598510895985720659020588742470481776117285329769630589137310008411339936229096789102195317396456922250617993694987181694042094700073866173132286133961992682458757394533251502364427735900804079744897779457323873642942759676381966508470051758356777082615806083710080656917313186806493973047429483747943842811305383036804540210662079920947649510274178434528768656733396763768518159331373826973080733848129330037735916717192883934483883936321217189139967529295554664607609159081548508883404338703506625468089922847842694694121144064317904647653233490081246207158493004895548735902135051666269664950573399024673335445710065039970158921953147274843703616062169630683623206455284215675324999474891699341713520567986740273270318706440459344713308600531394968706291024618203508727270943731996258952464375854478074334138856163815463605821387614222390270604897755835886390073122569452580026932715184698425284766028648709491239467018577785359038560173789567823384256888643479186189364698447311120843809573630863842118027473613339089049586314287039724595881230745617112497459269126941270933624542488720872353664128636192925449583846922451157674957710963990053568095264397882115070142107132508700311271575978256273081179489671021904632841940386317187870364557104750394428162418684027346295661987290087946897758172596965450)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [232515751838578998968530177625074589413004202974828412042332450761550636925510,51628794684085314006208603019680654594964090512955293427450440,51628377710591224475331738707441406154379876261071336564867723,422944693088177806535966325839872249701273661818670989089744765583,422941679662470113757141813430609506326250678861299714714151830160,51629088884306447090230058676135296704761395841012204670042809,3109815400085126236027799716538,51628377773450776476752266600249138786450231582262598365495995,3464721778320697842897181968442592061129915884904005707334621872669373,422940675326168497144294822935089490140249463915045602574019216062,51628377710591224475331738707441406143498363238858168866718400,31436620992189586916033,28383230020207781786728111778199262851056667840236105072231209379944088260,295005499576070600296907463,3464730012271457398132076302441739721386204907127517704570930620941000,36749301304219056882377,6302292212327792053085740728062755175961189469940436222667,32470161148235592417997,302259497341767511475602126,297423793991242603572085455,28383000844207672591828354883791961995791686313176282236417336445261202128,3464730012271457404119848689003298936639158937424766952822464739951318,2832481768008691151386056278744,6302292200999905451244111003860731017100559803935131321056,3723878398533314187198811390690,51628377710591224698366434552751596485603277896021347903881956,308303240906033337949962982,422943688334938624661766089963720659513942415157979051104897221399,257528946778035865971901215,842229881228037745122104509591476119306140668483685482765799657556659409078372955461624578254354724471624,769328625876217290540747337582544722368593892385637325,51629113404235100944451775129723835480224989533950397568140239,2416734624242149627904492618705,354654797660024918837129191980114174363021562730212557342756709976554167124947,159159039593191273378932427811705016808520085801688282064874023123111244778437152091292643,851205813525987541438626285436225680906615430300262888938494271803492270666331733560095901209362749604863]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 3797836962897934977795072502277358140790379557871252626571842775528159157842479665575851343676978772345562446687510355943734186507273674481202656777523074878669301023972715286692070857952092130275634762118436240410900908010061071996580680694152971375672504293398657612293018965859334597246888674721867654628489988561542303215621536808756608673911433357082808398197105130744848354469683872671024843813991583084852146725080088167175409072981058651220910503196621565085539330170736993518713223729100923862196431702193739407433770861947559553659085642690687105239049336618474370853682449371558079158539508612103379755016558486508258595031028127326525908195903812997824650448292646847497243640598922968267556301624439247526155558725198019087338912097529243571537252047089770384698700635724503294236933389864215611056407467332795528861155357230804216050847230574906854831399103730594240031394124756480963962863707979386179206722559748914509565377051892130324662703807963646501906866502778580768739346175010040711591391977658821750785886618207021063516156004645592366420939685776331622982663369749428707034587327772198436104714906139512226805453216953607872313843552212853201882378286175837772794976513154865791313453523280601684548645979933203499718046168953622883472210400509890175253597659504922692358376935929265873471743599787463375847181321837127118764388792041586012348498729723227776971838099591366434497366296929379453588426232637449682714906655660362315098339472875923786752671831325177762517959418229069581899482414502333760954570335940465219099408012996104444416214661262732135419740011507637908043109089528468572678524678723813515935785124720791982568406452530142631426131853312142438647154149423045196356779827819809772100845117108967669246625754551718996231977877577211305863378962043164807098876281057925225792914853050181144108870322005598425153558201364860458498778923859431145421677624851198835492337102895608478921472043398590126345846984529975722507636185158191089819180631035257280940000859883876509012995376135222336483430750004552534301642911427522630793339810207286015508998543247031179389483470014618739613917753658565206926472994162870402881542976752534145356373434806323733582215290461162044571975170844142848597176958546015075702431095157998515424002087226750548683667471340511361361204211882507050854459608148558324732190293890647860273875663570460298666041498028353221319110396227461442122579258710943795371566587901384407992345574078862542805881507536449597005389042874292723791363530815307664495669165835565038084498018828132334841939149696822476703954303997351888442679314002518911225031963654417266803100761592930333009277490878096271100351797507823130471773961493549964368511033064264490391710323042310298024452746242407198005176563512294746750620406985315188651235847620669419232462845635035249353522675722878840126075177094584382605469022148841394249524546772176091240287699026903516445772885347387894657205592855249233741195496972682921)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [51628377710593052690591930194726609310622306114349583819490394,422945697694147733505709890678149408074099823011840565796108387419,25962742190879372964783418978616420,25680714168521618998375,3763492480381408793662777607279,51628623005672621085123057428063824595115486160105703830602864,51628377710591224475331740702014032047775620333485906801214577,3464754694839817216222708626979473428696757293643093591377857827718258,6302385009644083379476242326644869975479012147837509977204,51628377710591225545794752095617201649326865349526461048833141,422941679662446159013395453514015031815716530675441052118592406654,3464721778320796000455762038728298908218488876149860295268908376409235,51628500406018754767455987400487661571831654584091390417716495,51628377710591224519960454353042951300382063299280701947266365,302259497323739918826587454,3464754694839817213229187809020917252280098576433591625636669761144127,28383000821169001802229394696983701668073889797982545387192054399491786050,2436545287220307378778097272131,3464721778320697914747892845860023967803595709517701257660429904004420,6302337114773926408456709873689217030168175003272144110918,3464744824223861260283457407727781573641028596882535379763303013041479,6302292200999905440355076317075999576159434411375615427912,6302331125540216626416551074988772558840360453260582995273,6302292200999905440367040342593724794295749024386200257866,6302331123712492151435378263554788160650646040953440060747,6302331127732469082412905452294299807914784982744481809740,51628990831543750571623322193190775989397317840096441523914061,51629137969072777512132497341036027700767548622616148195558734,51629137969075336567294525104851363485912989126094098204083535,769333375756538615975231499558251050288407774166402385,6302385011105585016807145244848554808195295167493442520402,51629088923230987401525013833325099758796859936421660666512723,6302337110022618790433920909043689551526150802898517116245,422942081396894365671490482667412246938386615853426725632462439766,28383418782628418389481934908889817573896719275720047548990520478615356759,3464721780932192936986397890902516712848623356854863310247667541362008,422942081396894366036865897444656820779984214726671548922798687577,51629137939141223979617388964619485528063219970166524002321754,51629137924163754977221060485166968745704421268145037955188059,51629137966079622158900591552949804364689748588464672634455388,6302385009644083379476242326644869975479012147837509977437,6302331123713071970810540059756468089325734898352595551582,3464721778320697914753008636830347623096843826855881982758600563377503,422942483401226426412758089404033896877199042854820672123314259296,51628990831541923248561754593930558552642057033354641488627041,3464754697050141676769826684014104963557988354281544750176555341071714,422940675326105639420374858129486625865601795489297509980857845091,3464730012271457383165202250148628397081426709772882548966361486214526,3464734948785129349777215354373656661327406312557236222488518465570175,51628598500710840167999258151167021923879260139117963094410625,194974266319607949639290828281910439752348743060138007829578012924822789983145589205779842,51628500406018754722854481049769709698340527565126048173409753,1556484491577647323426564308459237383894329881106382503883583458933085837523552946173990815205,3464772795389947743502495089758319173174762805980813988424190161470967,2379065194834043085583503499733010712044054475114346994388543198307444309892154879]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 12861934540984964160666329297219502261096878635206379054261516562009207897161529195174237955142131428712098917799348738661459132216472347287807462536524594873856402665279496026368781452069627779145270070115435868874799144492667024610832743613058155038967936531421896142720752710519513590824240736216437248705301348194052351180087024151157160191706211060877956719306878077160374133250716714807323083981558646237866803818889295724307807266588409711550447441584803150896747207608969866745549369431030280636496011534012993814511957718300795713353141674285578586501336723500659162575707544235421473571835046148845073038435276090372345154161730142802161533218553314934922153810038351985112377435575813656081162168828092620847256230251119810122596287536068855245272762487513152862070511523618153558727903052452101417759307862040589121001679973424218875628499105903718242419120498846173803060863546216909328048511010703254565687322783863963594366443652812044601756520955091221801740754835169543943982001545530926554604330706499918851246576410622556616275799032960742751219488250013055918371650105663201520522629961708756195549842557559696870228313227678320542097063775417885585308995582663938894701756741362453915214335458291814744758309146396491747016244131670733024925909067713218934981884511324922479743179117453943615214923306614759668689836361141010103321414395341274827603122600771729877873522168973276632171108885778893256065548286417572286116749037590787837979332123963601604894340821296348385727529942100735571030382678429537499316414097958594042952670017513554576041166478750240815962355882506604176307119010447000271608371988111881772583964851426055406773992582581542686456626558696703234755811850054312384331879759337910335581125955354102485039091730513260942192674969138752012040840988869655053045736430152989631620556573046548144968636712750904609961614052908765494410074253279151198630435633314063586568265443389718792038759324970718392176482539090677676305803323201123969552406420316142561702303959488945843376077238256176375355948561838017614331469480838320439265103144404087991627094851930005457207892871849939974614523080215310698914869787245204576691904055981935508304645302678041358854466395589000410833437597251092877030633961529088461412900718571042099281974887546419281639329976246809103432440153207189857263181405616618049987023575240748001997054145958243707788403280491269604689540952098769937122622380846308444811397431106351541690673797076873614068163079895445287394197695708636651318804354904492924330734988871352250751443259351334255908689405330697577906128679869601263785757860667321615956288431774772406824218065881205826953587755898878170975340403093326296007891078328433194706056098692288580263781531834760519115457869048461321947291844804117024009545167936043743583802248284238444999293860285197479557489072990363801432446493662561025476182551253965764434791493757568304547421617247783413665101122749741953266688202676914876169323638434897690700457473303359217513360199697621691428361120996551531891133986438663286563070821544)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [6302367041576151327328344176500633412748200970517557954066,6302292201000039277493372778024430829017584980566593127970,36750094003724708791843,232515751771187366251977085733969261128835416690857583257298195875103425578534,51628475886090100734686696728132495634580049984081962847847976,6302292201000083878995735811988949572525892524727996401203,6302382007352917595758273331265110584204343993084274427445,232516635086871734824093192996785668981411346171205757880550480572597658240890,15603808667061087889261021485941168760440568059861098894309204677766096138127612463043,6302292201000083878983770245008094476862625691726313834436,6302292200999905331440790120618838723263178559649580206023,696982703330798934585419044165379387541450,3464738239794244001168765411862656526692169016054607998903545664260047,28383405301005964425528955249869681645075410086318724268063848405224277977,6302292200999905456688628225558639115661099956531381553114,15603934648857380553499863865774445751234571965559251775872799594504373885271406430174,51628377773457718966341511565600576553977126288979748140763103,3464721783945520541018953409245132505173948474281078350874800827549664,10480733542890863343043468299951904312736287920049286394430729665750092528569242395532338440062947,49820572470663334015588708566979645410674639238263547411711978,6302292200999905424021522542611676500704089863072730990572,51628377710591224653764943490670704118000871490342149726029805,6302292200999905456688627982080535367580380096347331512302,422939670695588831878235603249631808452165243814095739079910901743,51628377770457621078755489681576561801969125625474347848058865,51628377710591225233584298046836268046090252300729343944837106,769322778442371256279393325270852712878236951980689395,51628500406018754589039132788817219053967461704045500946073588,127827371935010544301141146992682920450336244596405927624807323766000963837655318054848511]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 2497161710577782646747308816947481000056913682396109236202098716426375316606307365182590712058628071972403322251715485607742871277598697332197419358303188012407354202300884247099406114839846879577179844400293832522965392967600395623599716760124388785588629661087413091794441741337208065253705267090671312439167895055343643900355184136340776983180632207663248058300000366644487988807332647693565799814096968255601439105548383495762963410330375748096353942341276839586467824186930283580497035507493914217275291495244515372508257865319779198907218350774881209081379638512116248531294739911525884065310919726800718129295487537938783120375055145706010480856661613295415705280306214880942133057758888316930346183736194355921812905678745045478103823187447879365290521046539194103782876554800443742434741819970421657056379772385314530692474866144501404592773491120618533400229866035388207989513012549560427157883259008601793086188769254894914795662581076197109763364376803100964931681154247072657128247296318321421459688238100660142077099020181234562669745519491862072915168770808168550312522210227616157511448104948100648635649066295600292588742724022136137871866046784777635924748068719174975525958044130882281332903288386562771216412851860951862769133201331872981933005520904089663268753758034147939031341196510865694908253213513628804240757065373930537493948488468377323688965557045888465944715416579995194955482578542582932322203830974045744273476762606921612538626072567046190548667377980101544937333101512561564285394251994734463481360607642554121116795227497915709709997702248122573732173466378000956303807742607377059754042176519848824202096221049035319815268826848758454296528679319529753545785750811229911338183323047623074407680011713445270424215369847151121134385604400016980933171897579041665185643436237951142787813092860677624555936013936313052462549569469163086557507026995699714828089798206586492408588419551919602498046413530226717873332745086018205669034513346346146994019894469558558457983498952486445572089658881711606129015601915742587622660717036183761490904185933208244815020886418066766722046850136334491139804744520232508488160825333768279057512197449324650410247268843522721207414573170286628442801621887867439659523429333978187682794374366620921736356906087973959765891722791637322866957527397856092151886918187383587196990992815234276161438579740899147169273381543346613595406323351238331968265867644797656759958258044536986204287976087474615266999330218944998574752921471554805819604813675960170347295452070186449094063010555050677670260827170763003218739226475374265435346920990149608286161764294816991788209418144000927667635314337587888771736657443155399640076027269365098993614642093394114171077273936663252208550588712553408374812643330312774611621826648914224819255772545079016696090352977428299042358940074803747588685343859616654950912107728311793656793515645314255077477549255165209)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [28383000808003157317653649211628620103324635364775839817135667690513254436,422939670205175293024384943711144917029524202922388264927387076752,5149772753095977364092300684192431395342919783339028882264153245239443,310731128745075759460108437,343793215757241349820036469550025682265015512480189406488157145044446809573526,6302292200999905331444778535238407076588425055826158176542,51628377710591224475195625760673347722749979947851849824880927,31585856004691940589144340007748268962137098303027870616009288636393015585,51628377710591224475162952668109417876203872549105423878703394,6302292200999905331440790120618825423898517117222726977827,6302292200999905331440790120618825423898517117222727239972,31585856004691940589144342200402236394654591376857765078077260550210373926,4071374886409951772305619813048221384070450669927696524465012610746663,35340406017346007289508849755124005526526138349102743962436793864706378024,422945295272982882190450660923752204171855109881805712710691604778,35340406017346007289508849754856347552245832926785892085656599806555769132,31585856004691940589144340007748111069124193618287513114057944038235392301,4314014406414307530457623261090862738311258902195543413437581817858352,769322778442371256279393325270853746040026867813992912,51628696565457850960289276896877219465760993666747975076825558,28383122180421113184097079476169302850178897473113515545316457250712078807,15603719709787537051643680126714594753954114898196723469148927724141017470275854846425,31585856004691940589144350969679718333087110937371874339136998487620110810,232514868185834405955291758888957541983087666989203102732121413946785510869470,232514868185834406156257115095708125638645840742194567353241658425483402824167,15603808667061087875774465129800277398334209510720574723564521894733257030437891361272,127827372023967817851641681072538031442496742587755463986243007293236896260590699467852287]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 108579684671659915717760127760868088682817681983596331042195058010807847286266726813515282231879476684792652689136360751784435795093542052197273793975566944405099536433376607138877896127347778708180175414930659459669171145006924843646076431246883613495358222562906057617982426751795530296072036413400222031092695705240571676970065842702242858179440147825193618034498925429259012082051511872255977224884416252934433457086232364410632965048440056511088816236373096815045098935240714897900636175654852591541911013172510740551951944386480474821029539009666396066351908877527057963486157173592299272580667338091237566968581946172024105061583939262136870659366927398908624746490938829103110574472865854491618035080986963974477453127003877577889753952394690107836382581238957462598841521837386237145760546449477364736642222441933173947175534364368234205527166184267252348230203445779476727791467359908111562607004190864275304533582184197908071410543397531403143580299568725360669919730669598753931492154099542481713500675196846696341308633424892918833541508656775039940035147417683556054752917006230593881842236756267567010342339230785146185978288010844241619916648035275059723778915994050819789662933221515573660177522644231664636823013908387698130051837416525158873927394864427291254239266439928752982526723789082722290702748620213169731668824397485403315767595918939958076545493152369073312061612898653342249581072983984691008727066304273053084843332184666319973392023370048095007608670176237548902870544134609237697525362917052739759847510037989361084498184662370449961063819203157855034252255854479951573114598119153936376925394893473668066064351327556841396969993353721757998097926042852835709254372675225356056204226281376043324109981222955384124338096884839863874332672310780905413126122465910053061042669590516440392720752552288428283335014136779029610737648341348831491696119752942699689409918956479796096747139746539446653192349762306429037831533474402197974232045480164822829133951063916607215538685588356580879171088951461042019470944577304421799709981112770287334838964226692081501580311488905851270300581903073357291581431454841994015758625455511759905321620598438098097803480201056628942165211347745707135463595708097356277411751520936532562456636140411985994983378201768860179197003273769766955992769481281239175123931525064441201679838196881060240871942729321066119923666083754885926297585860513690265110483302112333009186495589361897427371317162810699574490341971798940484014112908908647742681736392108493085991667828383553542946642677251960481415506599115545071967282846746262176307742391284859355453902785074790070065652830797971533392802387652635587922161426333262526245348257615465017094629296036032345760415759226479654086708919265654243642640014069345248541322263066445158297244600985433667695971665518474574613215221818865303073523954637080274439093972408403043565789400959009659537921650678873302686524895788119624594191482881904081333989742754)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [93911471977828522495043130526227137802519159131065]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 442 s29 18944 (Replay.Compact.unpack 442 18944 99256099220168488950716894712773381588813933102033866664437962481706651992105004824550806409872979407449927109695645616993700215659633041913265201065504615499377852664455494647033427344265572942469405394177747206564457031531483728052204785324805360015546900250087752693201938791695728645522002349825335582724062183637194199420580524276478847106415767789562255761536317843380519408879507787455158931260321395836752552554027019111128582533750590445538977069971533555988775596120331613137397182959758585857708605261145064420724823299013050348229159144709027378665784529871513222901383443509315067064684937285177062932639358369679449830680940064222862798221463957362322670789284061403486414341216240530127100841807404446701021737342111053571597762082616413082765573843404572708467080988233110637589582390391380872696167088909694397560612229652767659217891949102734767525471420955570401584460974980786777198524782372246886856450427244233456061980108573616458124248847972383768983572276364702167120715642113242128351332997016232244154113506345411568793974437693410171925354591273038749748817037989275166320909331970011819233726077796582536246239047402931858171734503376608030939017970968130110776047241399958247973582164356844055342292891353427005105502058135664667321564746463515880492214810063501111056655883415791859960719163223655203944487809361624831659070615286446172493768463115037533666081876133519094195196026888118511035906534135708670193898197023247887868750284592479677088185336824333642655500801716283772581694135189373865930773717417635301070928421112472396742038919922563781618037666041869139823527805378772357181585481760080716341328005107752663547828828187060075929756694278792817958121312035527134594475709674102478718261756808080274796945557897066442693769495779653680988359440514968004559330815357213446650331623152061885778394437259668094356808666614501769258620810745752262211376469505301930952243637586148461758265038032352472232656861623187238359599036499278497859471637545128777042075094376741803598458196762768353013595571304606168444988902786991258462656131595677604339372262439815812647980388579569817277128388600089685468722688069879575732601110848770689317772321791912619597135369895676604284133385075432493599078170156715913243482576315898935148207458073243483939112208865409765079806072410540885909176800153785071287264572653751489490680744499008354536044055626260)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337520581971511939126372931282717407030361726915387983778545664 := by
  have h := step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))) 19385
  rw [show get s30 19385 = 231584178501592337520581971511939126372931282717407030361726915387983778545664 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have bit11 : assign z 60 = true := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (231584178501592337520581971511939126372931282717407030361726915387983778545664 : Nat).testBit i → i=28 ∨ i=41 ∨ i=44 ∨ i=52 ∨ i=65 ∨ i=112 ∨ i=121 ∨ i=157 ∨ i=183 ∨ i=192 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337520581971511939126372931282717407030361726915387983778545664 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337520581971511939126372931282717407030361726915387983778545664 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337520581971511939126372931282717407030361726915387983778545664 : Nat).testBit i.val → i.val=28 ∨ i.val=41 ∨ i.val=44 ∨ i.val=52 ∨ i.val=65 ∨ i.val=112 ∨ i.val=121 ∨ i.val=157 ∨ i.val=183 ∨ i.val=192 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
