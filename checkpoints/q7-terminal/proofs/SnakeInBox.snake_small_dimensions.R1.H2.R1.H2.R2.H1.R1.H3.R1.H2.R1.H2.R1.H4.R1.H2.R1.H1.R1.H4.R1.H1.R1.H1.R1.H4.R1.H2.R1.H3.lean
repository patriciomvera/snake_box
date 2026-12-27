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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275109379))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 10939949187))))) (.fork (.fork (.fork (.fork (leaf 58638879653990817760051331) (leaf 1089541)) (.fork (leaf 7147429601283) (leaf 20341569134595))) (.fork (.fork (leaf 11545744547843) (leaf 37934023614467)) (.fork (leaf 20342374440963) (leaf 81922811273347)))) (.fork (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 1105927) (leaf 39033266823171)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39033669476355) (leaf 39034206347267)) (.fork (leaf 39035280089091) (leaf 109410601984131))) (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 22541666164741)))) (.fork (.fork (.fork (leaf 22541666230281) (leaf 40134926082057)) (.fork (leaf 79791760533807327459983364) (leaf 92918464454789))) (.fork (.fork (leaf 110510650499205) (leaf 92919001325701)) (.fork (leaf 110511187370117) (.fork (leaf 110512261243017) (leaf 6198790635083801870468)))))) (.fork (.fork (.fork (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932)) (.fork (leaf 41232558546947) (leaf 41232692764675))) (.fork (.fork (leaf 41233498071043) (leaf 41234571812867)) (.fork (leaf 111609893707907) (leaf 111610027925635)))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (leaf 24740152582149))) (.fork (.fork (leaf 42334217707533) (leaf 42334217674757)) (.fork (leaf 81000833945388945089052676) (.fork (leaf 86321394720901) (leaf 95118293082253)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7527046280383705464964) (leaf 1171471)) (.fork (leaf 25840603766799) (leaf 81605370651179753903570950))) (.fork (.fork (leaf 81605370723245044522893318) (leaf 96217938927759)) (.fork (leaf 7600770206283894702214) (leaf 7600842271574514024582)))) (.fork (.fork (.fork (leaf 1187857) (leaf 18143082831885)) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140))) (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 97316511015049) (leaf 114908697059465))))) (.fork (.fork (.fork (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)) (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316))) (.fork (.fork (leaf 7674638256168252833928) (leaf 1204243)) (.fork (leaf 12645793161219) (leaf 14844816416771)))) (.fork (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 83023128322179) (leaf 85222151577731))) (.fork (.fork (leaf 116008477155459) (leaf 85222285795459)) (.fork (leaf 116008611373187) (.fork (leaf 98416693764227) (leaf 116008879808643)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 46730922074117) (leaf 83418980840616371454885892))) (.fork (.fork (leaf 86321931657363) (leaf 99516071190675)) (.fork (leaf 117108257235091) (leaf 99516339626131)))) (.fork (.fork (.fork (leaf 117108525670547) (leaf 117110136283283)) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117110136316053) (.fork (leaf 99516339626117) (leaf 117108525670533)))))) (.fork (.fork (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 1237015) (leaf 17044108140563))) (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301523)) (.fork (leaf 100615582834835) (leaf 118207768879251)))) (.fork (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 118209782161559) (leaf 100615985488019))) (.fork (.fork (leaf 118209782145171) (leaf 118209782210711)) (.fork (leaf 7895918115861830975622) (.fork (leaf 1253401) (leaf 31338296188951)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 48932092846103) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))) (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (leaf 119307280507029)))) (.fork (.fork (.fork (leaf 101715631349911) (leaf 119307817394327)) (.fork (leaf 119307280507017) (leaf 119309428007063))) (.fork (.fork (leaf 119309428072601) (leaf 6789122479188201341064)) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392))))) (.fork (.fork (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (leaf 32437673615379))) (.fork (.fork (leaf 50031738740763) (leaf 85232590831888008332066826)) (.fork (leaf 87421711769747) (leaf 102815008792731)))) (.fork (.fork (.fork (leaf 120407194837147) (leaf 102814874558611)) (.fork (leaf 120409073885339) (leaf 102815008776339))) (.fork (.fork (leaf 120407194820755) (leaf 120409073901723)) (.fork (leaf 120409073868947) (.fork (leaf 8043618172539877081226) (leaf 103914654638235)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 121506840682651) (leaf 103914386186389)) (.fork (leaf 121506572230805) (leaf 103914386186381))) (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 103914654638229) (leaf 121508719763613)))) (.fork (.fork (.fork (leaf 103914386137229) (leaf 8117288054694580748428)) (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724))) (.fork (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572)) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 86440483642843358226989070)))))) (.fork (.fork (.fork (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350)) (.fork (leaf 86441664369572614550765582) (leaf 105014166282395))) (.fork (.fork (leaf 122606352326807) (leaf 122606218076311)) (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)))) (.fork (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 8191210140077751713934) (leaf 1318945))) (.fork (.fork (leaf 35736342749209) (leaf 53328528793625)) (.fork (leaf 35736342749201) (.fork (leaf 53328528793617) (leaf 53330676293663)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 35736342700049) (leaf 53330676293657)) (.fork (leaf 53330676293649) (leaf 88521357631641))) (.fork (.fork (leaf 88521357631633) (leaf 88521357598865)) (.fork (leaf 88521223381137) (leaf 8265006124671624741008)))) (.fork (.fork (.fork (leaf 1335331) (leaf 91820295217283)) (.fork (leaf 94019318472835) (leaf 124805644050563))) (.fork (.fork (leaf 94019452690563) (leaf 98417499201667)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 8338730055520019054755)))))) (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 24741763391493)) (.fork (leaf 55528357437477) (leaf 99517145063587))) (.fork (.fork (leaf 125905424130211) (leaf 99517413499043)) (.fork (leaf 125906229436579) (leaf 99517413531813)))) (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (leaf 125905424130181))) (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 6641602578041397330052)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8412526040113757855906) (leaf 8412490009117514285188)) (.fork (leaf 8412526040113757855876) (leaf 1368103))) (.fork (.fork (leaf 88859811120685952352403462) (leaf 100616656707747)) (.fork (leaf 100617059377319) (leaf 127005875314855)))) (.fork (.fork (.fork (leaf 100617059360931) (leaf 127005338427555)) (.fork (leaf 127005875298467) (leaf 127005875364007))) (.fork (.fork (leaf 8486285992611741450374) (leaf 1384489)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347826477860678582280)))))) (.fork (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 97318121824421)) (.fork (leaf 101716168335525) (leaf 92919941079177))) (.fork (.fork (leaf 128104447402149) (leaf 101716705222823)) (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240)))) (.fork (.fork (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)) (.fork (leaf 1400875) (leaf 32438747504683))) (.fork (.fork (leaf 32438613270563) (leaf 58827831877675)) (.fork (leaf 102816082649251) (.fork (leaf 129205167055019) (leaf 129205167022243)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 6862972516324592599178) (leaf 8633859947400709554314)) (.fork (leaf 8633913991695816810634) (leaf 8633913990596238000266))) (.fork (.fork (leaf 8633913991695749628042) (leaf 1417261)) (.fork (leaf 59926672416811) (leaf 24741897609229)))) (.fork (.fork (.fork (leaf 59926403964965) (leaf 59926403964941)) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 103915728511147) (leaf 130304007577771))))) (.fork (.fork (.fork (.fork (leaf 103915460059301) (leaf 130303739125925)) (.fork (leaf 8707709976289488437388) (leaf 1433647))) (.fork (.fork (leaf 26941189349415) (leaf 61026184060971)) (.fork (leaf 61026184060967) (leaf 61026049810471)))) (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957943850287122169870) (leaf 97318524510375))) (.fork (.fork (leaf 105015240155303) (leaf 131403384971431)) (.fork (leaf 131404458746027) (.fork (leaf 131404458746023) (leaf 8781505959783715651750)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)) (.fork (leaf 8781505959233624260750) (leaf 1450033))) (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 35737416622121) (leaf 26941189333009)))) (.fork (.fork (.fork (leaf 35737416622097) (leaf 35737416605737)) (.fork (leaf 26941055115281) (leaf 35737416605713))) (.fork (.fork (leaf 35737416572945) (leaf 132503030849705)) (.fork (leaf 132503030849681) (.fork (leaf 132503030833297) (leaf 132503030800529)))))) (.fork (.fork (.fork (.fork (leaf 7084346957107568115856) (leaf 1466419)) (.fork (leaf 63225878470707) (leaf 63225878437923))) (.fork (.fork (leaf 63225878437907) (leaf 133602945179827)) (.fork (leaf 133603213615283) (leaf 133602810945699)))) (.fork (.fork (.fork (leaf 133602810945683) (leaf 133603213631667)) (.fork (leaf 133602945163427) (leaf 133602945163411))) (.fork (.fork (leaf 133603213598883) (leaf 133603213598867)) (.fork (leaf 103916265447589) (.fork (leaf 101716973625493) (leaf 134702859460773)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)) (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028))) (.fork (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)) (.fork (leaf 1499191) (leaf 93696104730989123407855654)))) (.fork (.fork (.fork (leaf 135802505339063) (leaf 101717107859607)) (.fork (leaf 105015642742935) (leaf 135801968320663))) (.fork (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)) (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654))))) (.fork (.fork (.fork (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630)) (.fork (leaf 1515577) (leaf 35737953443865))) (.fork (.fork (leaf 101717107974313) (leaf 101717107974297)) (.fork (leaf 136901614297269) (leaf 101717107875993)))) (.fork (.fork (.fork (leaf 136901614297257) (leaf 136901614297241)) (.fork (leaf 101716973658265) (leaf 136901614280873))) (.fork (.fork (leaf 136901614280857) (leaf 136901614182553)) (.fork (leaf 9150449853405299277976) (.fork (leaf 1531963) (leaf 94902964506261946789871642)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)) (.fork (leaf 94905178124558541550600218) (leaf 103916399583387))) (.fork (.fork (leaf 105015911211163) (leaf 102816351084699)) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)))) (.fork (.fork (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)) (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882))) (.fork (.fork (leaf 1548349) (leaf 35738222026797)) (.fork (leaf 68723839311931) (.fork (leaf 68723570860077) (leaf 68723839311917)))))) (.fork (.fork (.fork (.fork (leaf 103916399665309) (leaf 139100906021045)) (.fork (leaf 103916399599773) (leaf 139100906021021))) (.fork (.fork (leaf 103915996946589) (leaf 139100905971869)) (.fork (leaf 139100905906333) (leaf 1564735)))) (.fork (.fork (.fork (leaf 35738356244535) (leaf 35738356244527)) (.fork (leaf 35738356244511) (leaf 69823350956091))) (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 34638576082975)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69823216705583) (leaf 69823216705567)) (.fork (leaf 69823216607263) (leaf 105015911309487))) (.fork (.fork (leaf 105015911309471) (leaf 140200551866551)) (.fork (leaf 105015911243935) (leaf 140200551866527)))) (.fork (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 140200551833759) (leaf 9371810785588751483038))) (.fork (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)) (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160))))) (.fork (.fork (.fork (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)) (.fork (leaf 55531042086981) (leaf 97926090784102505085681668))) (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 117111747289221) (leaf 125907840311429))) (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (.fork (leaf 8412670170696942895236) (leaf 70)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 198) (leaf 6912811079)) (.fork (leaf 4899528711) (leaf 5839052807))) (.fork (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)) (.fork (leaf 13893181639) (leaf 14430052551)))) (.fork (.fork (.fork (leaf 15503794375) (leaf 13490512007)) (.fork (leaf 14430101703) (leaf 15503843527))) (.fork (.fork (leaf 15503909063) (leaf 14430036103)) (.fork (leaf 15503777927) (.fork (leaf 69521130762156212991049862) (leaf 1646665)))))) (.fork (.fork (.fork (.fork (leaf 57729259987013) (leaf 57729796874311)) (.fork (leaf 57729259986953) (leaf 114912455614661))) (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 110514274869385) (leaf 119311039013063)))) (.fork (.fork (.fork (leaf 128107132035271) (leaf 128107668906183)) (.fork (leaf 119310502125705) (leaf 128106595147913))) (.fork (.fork (leaf 8560262142083443753096) (leaf 74)) (.fork (leaf 202) (.fork (leaf 817072465783336024931681452042) (leaf 13893214411)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (leaf 15772278987))) (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (leaf 70730204155725631133859978)))) (.fork (.fork (.fork (leaf 1679437) (leaf 44535388921925)) (.fork (leaf 51132727140427) (leaf 59928820162635))) (.fork (.fork (leaf 44535388921869) (leaf 51132458688581)) (.fork (leaf 59929625469003) (.fork (leaf 51132458688525) (leaf 114912724082885)))))) (.fork (.fork (.fork (.fork (leaf 121510062301387) (leaf 114912724082829)) (.fork (leaf 121509793849541) (leaf 130305886871749))) (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 121509793849485) (leaf 130305886871693)))) (.fork (.fork (.fork (leaf 8707854109071898083468) (leaf 1695823)) (.fork (leaf 44535523139655) (leaf 52232104534087))) (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 114912858300615) (.fork (leaf 122609439695047) (leaf 131405532717255)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 113813078204559) (leaf 44535388905489)) (.fork (leaf 53331750363153) (leaf 132505178579145))) (.fork (.fork (leaf 132505178546321) (leaf 8855446076609906966728)) (.fork (leaf 63228026200147) (leaf 133605092925651)))) (.fork (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605361377491) (leaf 133605092909203))) (.fork (.fork (leaf 133605361344659) (leaf 8043744303020015894674)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762974726248130400632852) (leaf 121510330785989)))))) (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 119311307415701)) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540))) (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)))) (.fork (.fork (.fork (leaf 1761367) (leaf 119311441748167)) (.fork (leaf 122610110881991) (leaf 135804250415303))) (.fork (.fork (leaf 119311441649815) (leaf 122609976631495)) (.fork (leaf 118211661586583) (.fork (leaf 122609976533143) (leaf 135804116066455)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9076798002144061571222) (leaf 1777753)) (.fork (leaf 53332287348761) (leaf 53332287332377))) (.fork (.fork (leaf 48933972287513) (leaf 53332287234073)) (.fork (leaf 136903762043093) (leaf 119311441764505)))) (.fork (.fork (.fork (leaf 136903762043033) (leaf 136903762026697)) (.fork (leaf 119311307448473) (leaf 136903762026649))) (.fork (.fork (leaf 136903761928345) (leaf 9150593986187843240136)) (.fork (leaf 8265118743802991411352) (leaf 9150593986187843240088))))) (.fork (.fork (.fork (.fork (leaf 9150593986187843141784) (leaf 9150593986187708924056)) (.fork (leaf 1794139) (leaf 52233044189259))) (.fork (.fork (leaf 51133398212635) (leaf 104576584825608357357961242)) (.fork (leaf 122610379350219) (leaf 121510733439179)))) (.fork (.fork (.fork (leaf 138003542139083) (leaf 121510733373595)) (.fork (leaf 122610245066955) (leaf 138003676356811))) (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 9224371956933029675162) (.fork (leaf 1810525) (leaf 68725987057755)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68725718605909) (leaf 53332555767885)) (.fork (leaf 68725987057749) (leaf 68725987057741))) (.fork (.fork (leaf 105180088500219139439820828) (leaf 121510733455517)) (.fork (leaf 121510330736797) (leaf 139103053717661)))) (.fork (.fork (.fork (leaf 139103053652125) (leaf 9298167940976811344076)) (.fork (leaf 1826911) (leaf 69825498701915))) (.fork (.fork (leaf 69825498701911) (leaf 69825498701855)) (.fork (leaf 69825364451359) (.fork (leaf 69825364418591) (leaf 140202699612375)))))) (.fork (.fork (.fork (.fork (leaf 140202699612319) (leaf 140202699579551)) (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766))) (.fork (.fork (leaf 9371954918371161129118) (leaf 9371954918370892693662)) (.fork (leaf 53332690051161) (leaf 53332690051153)))) (.fork (.fork (.fork (leaf 53332555800657) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))) (.fork (.fork (leaf 106390194929469984315408416) (leaf 1859683)) (.fork (leaf 133606166798563) (.fork (leaf 133606435234019) (leaf 133606032564387)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133606435250403) (leaf 133606166782115)) (.fork (leaf 133606435217571) (leaf 8634112179769926238370))) (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598678076771388835266596)) (.fork (leaf 130307497681061) (leaf 125909316706469)))) (.fork (.fork (.fork (leaf 130307766132901) (leaf 128108474179749)) (.fork (leaf 134706081079461) (leaf 9003074085041039229124))) (.fork (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076))))) (.fork (.fork (.fork (.fork (leaf 9003074085041038983332) (leaf 1892455)) (.fork (leaf 61029942616135) (leaf 57731273252903))) (.fork (.fork (leaf 65428391780423) (leaf 61029808136231)) (.fork (leaf 128108608643271) (leaf 131407277777095)))) (.fork (.fork (.fork (leaf 128108608413863) (leaf 131407143526599)) (.fork (leaf 127008828350631) (leaf 135805726941383))) (.fork (.fork (leaf 131407143297191) (leaf 135805189808295)) (.fork (leaf 9076870068535266394278) (.fork (leaf 1908841) (leaf 57731139051561)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132506789404901) (leaf 136904835916005)) (.fork (leaf 136905372803303) (leaf 132506789404841))) (.fork (.fork (leaf 136904835915945) (leaf 136905372803301)) (.fork (leaf 132506789388489) (leaf 132506789388457)))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 136905372803273)) (.fork (leaf 136905372803241) (leaf 132506789159081))) (.fork (.fork (leaf 136904835670185) (leaf 9150666052579048063144)) (.fork (leaf 8855486620552901755048) (.fork (leaf 9150634525732254580904) (leaf 9150666052578913616040)))))) (.fork (.fork (.fork (.fork (leaf 61030211084363) (leaf 61030076604459)) (.fork (leaf 131407546245323) (leaf 130307900334283))) (.fork (.fork (leaf 138004616011979) (leaf 130307900137643)) (.fork (leaf 131407411962059) (leaf 131407411765419)))) (.fork (.fork (.fork (leaf 129207851638955) (leaf 138004481532075)) (.fork (leaf 9224444023324234498218) (leaf 1941613))) (.fork (.fork (leaf 59930565189677) (leaf 68726792478765)) (.fork (leaf 68726792429613) (.fork (leaf 59930162339885) (leaf 68726792233005)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132507057873125) (leaf 139104396091627)) (.fork (leaf 139104127639781) (leaf 139104396091621))) (.fork (.fork (leaf 132507057823949) (leaf 139104396091597)) (.fork (leaf 139104396091565) (leaf 9298240007368016167084)))) (.fork (.fork (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140)) (.fork (leaf 9298240007367613317292) (leaf 1957999))) (.fork (.fork (leaf 69826438324271) (leaf 69826438291503)) (.fork (leaf 110621361578709332567834702) (leaf 110620845065368920025317422))))) (.fork (.fork (.fork (.fork (leaf 132507192090855) (leaf 140203907735787)) (.fork (leaf 132507192090799) (leaf 140203907735783))) (.fork (.fork (leaf 132507192058031) (leaf 140203907735727)) (.fork (leaf 140203773485231) (leaf 140203773452463)))) (.fork (.fork (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462)) (.fork (leaf 141303419363565) (leaf 141303419363561))) (.fork (.fork (leaf 141303419363537) (leaf 141303419363505)) (.fork (leaf 141303419347177) (.fork (leaf 141303419347153) (leaf 141303419347121)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141303419314385) (leaf 141303419314353)) (.fork (leaf 141303419117745) (leaf 8892402629997261095088))) (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (leaf 8255348851)))) (.fork (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (leaf 7986896947))) (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 8255332403) (.fork (leaf 7718330451) (leaf 16577896691)))))) (.fork (.fork (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (leaf 16443662515))) (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (leaf 16577880243)))) (.fork (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (leaf 16309313747))) (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (.fork (leaf 2007157) (leaf 68727329415269)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727329415253) (leaf 64329148571733)) (.fork (leaf 139104933028083) (leaf 136905641320677))) (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576229) (leaf 139104664576213)))) (.fork (.fork (.fork (leaf 139104664576181) (leaf 134706483732693)) (.fork (leaf 134706483732661) (leaf 134706483601589))) (.fork (.fork (leaf 9298276040562678857908) (leaf 2023543)) (.fork (leaf 69826975260775) (.fork (leaf 69826975260759) (leaf 69826975260727)))))) (.fork (.fork (.fork (.fork (leaf 140204444672243) (leaf 136905775538407)) (.fork (leaf 136905775538391) (leaf 136905775538359))) (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 140204310421687) (leaf 135805995376823)))) (.fork (.fork (.fork (leaf 135805995245751) (leaf 141303956299961)) (.fork (leaf 141303956185305) (leaf 141303956185273))) (.fork (.fork (leaf 136904835801273) (leaf 9187586568371679461560)) (.fork (leaf 2056315) (.fork (leaf 69827377979507) (leaf 68727732068459)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727732068443) (leaf 68727732068411)) (.fork (leaf 69827243696219) (leaf 69827243696187))) (.fork (.fork (leaf 67627683504187) (leaf 140204713140467)) (.fork (leaf 139105067229419) (leaf 139105067229403)))) (.fork (.fork (.fork (leaf 139105067229371) (leaf 140204578857195)) (.fork (leaf 140204578857179) (leaf 140204578857147))) (.fork (.fork (leaf 138005018665147) (leaf 138005018534075)) (.fork (leaf 9372081034554964132026) (.fork (leaf 2072701) (leaf 68727732019293)))))) (.fork (.fork (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304224768189)) (.fork (leaf 141304224719069) (leaf 9335178535360133824700)))) (.fork (.fork (.fork (leaf 2089087) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 141304358985967)) (.fork (leaf 141304358887647) (.fork (leaf 141304358887615) (leaf 9408965512754617893054)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2105473) (leaf 70927023841377)) (.fork (leaf 70927023841345) (leaf 70927023611969))) (.fork (.fork (leaf 70926889394241) (leaf 141304359002361)) (.fork (leaf 141304359002353) (leaf 141304358969585)))) (.fork (.fork (.fork (leaf 141304224751857) (leaf 9482770506747171569856)) (.fork (leaf 9482770506746634698944) (leaf 9482770504547611443392))) (.fork (.fork (leaf 9482761497348356702400) (leaf 3187075)) (.fork (leaf 3195139) (leaf 3227907))))) (.fork (.fork (.fork (.fork (leaf 3252619) (leaf 3260675)) (.fork (leaf 3285391) (leaf 3326211))) (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3482023) (leaf 3514795)))) (.fork (.fork (.fork (leaf 3547567) (leaf 3383707)) (.fork (leaf 3211529) (leaf 3178765))) (.fork (.fork (leaf 3211535) (leaf 3244303)) (.fork (leaf 3326223) (.fork (leaf 3457297) (leaf 3277077)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3277079) (leaf 3408153)) (.fork (leaf 3424537) (leaf 3490073))) (.fork (.fork (leaf 3277083) (leaf 3326235)) (.fork (leaf 3359007) (leaf 3408159)))) (.fork (.fork (.fork (leaf 3490079) (leaf 3522847)) (.fork (leaf 3211559) (leaf 3227943))) (.fork (.fork (leaf 3408169) (leaf 3424553)) (.fork (leaf 3506473) (.fork (leaf 3375405) (leaf 3391789)))))) (.fork (.fork (.fork (.fork (leaf 3457325) (leaf 3359023)) (.fork (leaf 3408175) (leaf 3457327))) (.fork (.fork (leaf 3522863) (leaf 3359031)) (.fork (leaf 3408183) (leaf 3424567)))) (.fork (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3440955) (leaf 3473723))) (.fork (.fork (leaf 3522875) (leaf 3350935)) (.fork (leaf 3375425) (.fork (leaf 3408193) (leaf 3440961)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3473729) (leaf 3506497)) (.fork (leaf 3522881) (leaf 3547567))) (.fork (.fork (leaf 3227973) (leaf 3211591)) (.fork (leaf 3227975) (leaf 3260743)))) (.fork (.fork (.fork (leaf 3342663) (leaf 3162443)) (.fork (leaf 3195211) (leaf 3244363))) (.fork (.fork (leaf 3260747) (leaf 3342667)) (.fork (leaf 3391829) (leaf 3424597))))) (.fork (.fork (.fork (.fork (leaf 3359067) (leaf 3178845)) (.fork (leaf 3375457) (leaf 3408225))) (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3391845) (leaf 3424613)))) (.fork (.fork (.fork (leaf 3211631) (leaf 3244399)) (.fork (leaf 3285391) (leaf 3342703))) (.fork (.fork (leaf 3482023) (leaf 3252619)) (.fork (leaf 3449251) (.fork (leaf 3187075) (leaf 3219847)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (leaf 3473789))) (.fork (.fork (leaf 3506557) (leaf 3539325)) (.fork (leaf 3359103) (leaf 3383707)))) (.fork (.fork (.fork (leaf 3408255) (leaf 3441023)) (.fork (leaf 3506559) (leaf 3539327))) (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 1138695) (.fork (leaf 1138823) (leaf 9664782352)))))) (.fork (.fork (.fork (.fork (leaf 10200743943) (leaf 10201653272)) (.fork (leaf 10603446279) (leaf 10604306462))) (.fork (.fork (leaf 11677319175) (leaf 11678048302)) (.fork (leaf 12080021511) (leaf 12080701492)))) (.fork (.fork (.fork (leaf 12482723847) (leaf 12483354682)) (.fork (leaf 1695751) (leaf 1105999))) (.fork (.fork (leaf 1695879) (leaf 14227767303)) (.fork (leaf 14228185172) (.fork (leaf 15033171975) (leaf 15033491552)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15301640199) (leaf 15301927012)) (.fork (leaf 16107044871) (leaf 16107233392))) (.fork (.fork (leaf 16643981319) (leaf 16644104312)) (.fork (leaf 16912449543) (leaf 16912539772)))) (.fork (.fork (.fork (leaf 17046683655) (leaf 17046757502)) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 10603446283) (leaf 10604339230))))) (.fork (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (leaf 12080734260))) (.fork (.fork (leaf 12482723851) (leaf 12483387450)) (.fork (leaf 1695755) (leaf 1695883)))) (.fork (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 15033171979) (leaf 15033524320))) (.fork (.fork (leaf 15301959780) (leaf 16107044875)) (.fork (leaf 16107266160) (.fork (leaf 16643981323) (leaf 16644137080)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 17046683659) (leaf 17046790270))) (.fork (.fork (leaf 83572547584016) (leaf 86871082516496)) (.fork (leaf 95667175669776) (leaf 98965710602256)))) (.fork (.fork (.fork (leaf 13892714512) (leaf 123154966773776)) (.fork (leaf 136349106503696) (leaf 138548129792016))) (.fork (.fork (leaf 139647641436176) (leaf 86871619387416)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 102264782405656)))))) (.fork (.fork (.fork (.fork (leaf 10201194520) (leaf 13892780056)) (.fork (leaf 116558433779736) (leaf 123155503644696))) (.fork (.fork (leaf 125354526933016) (leaf 131951596797976)) (.fork (leaf 136349643374616) (leaf 138548666662936)))) (.fork (.fork (.fork (leaf 139648178307096) (leaf 95668115193886)) (.fork (leaf 98966650126366) (leaf 102265185058846))) (.fork (.fork (leaf 10603847710) (leaf 13892829214)) (.fork (leaf 116558836432926) (.fork (leaf 123155906297886) (leaf 125354929586206)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131951999451166) (leaf 136350046027806)) (.fork (leaf 138549069316126) (leaf 139648580960286))) (.fork (.fork (leaf 98967723868206) (leaf 102266258800686)) (.fork (leaf 11677589550) (leaf 13892960302)))) (.fork (.fork (.fork (leaf 116559910174766) (leaf 123156980039726)) (.fork (leaf 125356003328046) (leaf 131953073193006))) (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 139649654702126) (.fork (leaf 102266661453876) (leaf 12080242740)))))) (.fork (.fork (.fork (.fork (leaf 13893009460) (leaf 116560312827956)) (.fork (leaf 123157382692916) (leaf 125356405981236))) (.fork (.fork (leaf 131953475846196) (leaf 136351522422836)) (.fork (leaf 138550545711156) (leaf 139650057355316)))) (.fork (.fork (.fork (leaf 12482895930) (leaf 13893058618)) (.fork (leaf 116560715481146) (leaf 123157785346106))) (.fork (.fork (leaf 125356808634426) (leaf 131953878499386)) (.fork (leaf 136351925076026) (.fork (leaf 138550948364346) (leaf 139650460008506)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 14227767375) (leaf 14228774996)) (.fork (leaf 15033172047) (leaf 15034081376))) (.fork (.fork (leaf 15302516836) (leaf 16107044943)) (.fork (leaf 16107823216) (leaf 16643981391)))) (.fork (.fork (.fork (leaf 16644694136) (leaf 16912449615)) (.fork (leaf 16913129596) (leaf 17046683727))) (.fork (.fork (leaf 17047347326) (leaf 123159530176596)) (.fork (leaf 125358553464916) (.fork (leaf 131955623329876) (leaf 136353669906516)))))) (.fork (.fork (.fork (.fork (leaf 138552693194836) (leaf 139652204838996)) (.fork (leaf 125359358771296) (leaf 131956428636256))) (.fork (.fork (leaf 136354475212896) (leaf 138553498501216)) (.fork (leaf 139653010145376) (leaf 131956697071716)))) (.fork (.fork (.fork (leaf 136354743648356) (leaf 138553766936676)) (.fork (leaf 139653278580836) (leaf 136355548954736))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩,⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 3, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 17, 33] (by decide)),⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩,⟨(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 35] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 35] (by decide)),⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [7, 21, 37] (by decide)),(m.upC 5 0 [1, 21, 37] (by decide))⟩,⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),⟨(m.upC 5 1 [7, 1, 13] (by decide)),(m.upC 5 1 [7, 13, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩,⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 7 (by decide)),(m.upC 7 0 [6, 5, 15] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.upC 7 1 [6, 3, 23] (by decide)),(m.upC 7 1 [6, 3, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩,⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.upC 8 0 [12, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [10, 0, 40] (by decide)),⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [11, 1, 41] (by decide)),(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 1] (by decide)),(m.upC 9 1 [11, 13, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 13, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 25, 41] (by decide)),⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 1 [13, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 14] (by decide))⟩⟩,⟨⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 15, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 11 0 [10, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [10, 15, 27] (by decide)),(m.upC 11 1 [10, 15, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 3, 43] (by decide)),(m.upC 11 1 [10, 27, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [13, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [13, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [8, 28, 44] (by decide)),⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.upC 13 1 [12, 15, 29] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 13 1 [12, 15, 45] (by decide)),(m.upC 13 1 [12, 9, 29] (by decide))⟩,⟨(m.upC 13 1 [12, 9, 45] (by decide)),(m.upC 13 1 [12, 5, 29] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [12, 5, 45] (by decide)),(m.upC 13 1 [12, 29, 45] (by decide))⟩,⟨(m.upC 13 1 [15, 9, 29] (by decide)),(m.upC 13 1 [15, 29, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 13 1 [9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),⟨(m.upC 14 0 [12, 10, 6] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 30] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [15, 10, 46] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 31] (by decide)),⟨(m.upC 15 0 [14, 7, 47] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 13, 11] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 13, 7] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [13, 11, 7] (by decide)),(m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 16 (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 0, 48] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 24, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 0, 48] (by decide)),⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 1, 49] (by decide)),⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩,⟨⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 22, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩,⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.upC 19 1 [18, 17, 23] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [18, 23, 27] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 28] (by decide)),⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩,⟨(m.upC 21 0 [20, 23, 53] (by decide)),(m.upC 21 0 [20, 17, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 0 [20, 17, 53] (by decide)),(m.upC 21 0 [20, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 29] (by decide)),(m.upC 21 1 [20, 23, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩,⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩,⟨⟨(m.upC 22 0 [23, 20, 18] (by decide)),(m.upC 22 0 [23, 20, 54] (by decide))⟩,⟨(m.upC 22 0 [23, 18, 54] (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 18, 30] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 30, 54] (by decide)),⟨(m.upC 22 1 [18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 19] (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 31] (by decide)),(m.upC 23 0 [22, 19, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [21, 19, 31] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 7] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [19, 31, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 7, 55] (by decide)),⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩,⟨(m.upC 25 1 [27, 29, 17] (by decide)),⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.upC 25 1 [29, 17, 57] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.sepC 26 (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 26 1 [27, 30, 58] (by decide)),(m.upC 26 1 [27, 18, 10] (by decide))⟩,⟨(m.upC 26 1 [30, 18, 10] (by decide)),(m.upC 26 1 [18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩,⟨(m.sepC 27 (by decide)),(m.upC 27 0 [31, 19, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩,⟨(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide)),⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.upC 28 1 [29, 20, 12] (by decide))⟩⟩,⟨⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.upC 28 1 [24, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 31, 21] (by decide))⟩,⟨(m.upC 29 0 [28, 31, 61] (by decide)),⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 1 [28, 25, 13] (by decide)),(m.upC 29 1 [28, 25, 61] (by decide))⟩,⟨(m.upC 29 1 [28, 21, 13] (by decide)),(m.upC 29 1 [28, 13, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [25, 21, 13] (by decide)),(m.upC 29 1 [25, 13, 61] (by decide))⟩,⟨(m.upC 29 1 [21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 28, 26] (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩,⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 26, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 62] (by decide)),⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 50] (by decide))⟩,⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩,⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩,⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 0 [36, 39, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 53] (by decide)),⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.sepC 38 (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.upC 38 1 [39, 36, 34] (by decide)),⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.upC 39 0 [37, 35, 7] (by decide))⟩,⟨(m.upC 39 0 [35, 47, 7] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩,⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 41 1 [43, 45, 33] (by decide)),(m.upC 41 1 [43, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 42 (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [40, 34, 10] (by decide)),⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 35, 11] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩,⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [45, 36, 60] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 60] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 37] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩⟩,⟨⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.upC 45 1 [41, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩,⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [44, 62, 14] (by decide)),⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)),(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩,⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 47 0 [45, 43, 39] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.sepC 48 (by decide))⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 53, 17] (by decide)),(m.upC 49 1 [48, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 49 1 [51, 53, 17] (by decide)),(m.upC 49 1 [51, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 0 [54, 58, 34] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [48, 34, 18] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),⟨(m.sepC 51 (by decide)),(m.upC 51 0 [49, 35, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 48, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 21] (by decide)),⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩,⟨⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 63] (by decide)),(m.upC 55 1 [54, 51, 63] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 63, 39] (by decide)),(m.upC 55 1 [54, 63, 23] (by decide))⟩,⟨(m.upC 55 1 [53, 51, 63] (by decide)),⟨(m.upC 55 1 [53, 63, 39] (by decide)),(m.upC 55 1 [53, 63, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 55 1 [51, 63, 39] (by decide)),(m.upC 55 1 [51, 63, 23] (by decide))⟩,⟨(m.upC 55 1 [63, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩,⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩,⟨⟨(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩,⟨(m.upC 58 0 [56, 62, 50] (by decide)),⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.upC 59 1 [58, 63, 27] (by decide))⟩,⟨(m.upC 59 1 [63, 51, 43] (by decide)),(m.upC 59 1 [63, 51, 27] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩,⟨(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide)),⟨(m.sepC 61 (by decide)),(m.upC 61 0 [60, 53, 45] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [60, 63, 29] (by decide))⟩,⟨(m.upC 61 1 [63, 57, 45] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [63, 60, 54] (by decide))⟩,⟨(m.upC 62 1 [63, 54, 46] (by decide)),⟨(m.upC 62 1 [63, 54, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 1 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 1 [62, 61, 55] (by decide)),(m.upC 63 1 [62, 59, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [61, 59, 55] (by decide)),(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide)),(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 0 5 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 3 1 (by decide)),(m.bitC 5 0 (by decide))⟩⟩,⟨⟨(m.bitC 6 1 (by decide)),(m.bitC 6 2 (by decide))⟩,⟨(m.bitC 6 5 (by decide)),⟨(m.bitC 7 3 (by decide)),(m.bitC 9 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 10 3 (by decide)),(m.bitC 11 1 (by decide))⟩,⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩⟩,⟨⟨(m.bitC 12 3 (by decide)),(m.bitC 12 5 (by decide))⟩,⟨(m.bitC 14 0 (by decide)),(m.bitC 14 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 14 4 (by decide)),(m.bitC 14 5 (by decide))⟩,⟨(m.bitC 18 1 (by decide)),(m.bitC 18 2 (by decide))⟩⟩,⟨⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩,⟨(m.bitC 19 4 (by decide)),⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 21 3 (by decide)),(m.bitC 22 0 (by decide))⟩,⟨(m.bitC 22 1 (by decide)),(m.bitC 22 3 (by decide))⟩⟩,⟨⟨(m.bitC 22 5 (by decide)),(m.bitC 26 0 (by decide))⟩,⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩,⟨(m.bitC 28 2 (by decide)),(m.bitC 28 3 (by decide))⟩⟩,⟨⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.bitC 31 0 (by decide)),⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩,⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 33 2 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩,⟨⟨(m.bitC 36 3 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 44 0 (by decide)),(m.bitC 45 0 (by decide))⟩,⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩⟩,⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 54 5 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.conC 8 (by decide)),⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩,⟨⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩,⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩⟩,⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 0 4 1 (by decide)),⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩,⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 25 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 28 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩,⟨(m.pairC 2 0 38 1 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩,⟨(m.pairC 2 1 41 0 (by decide)),⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩,⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩,⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩,⟨(m.pairC 4 0 25 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 28 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩,⟨(m.pairC 4 0 38 1 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩,⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩,⟨(m.pairC 4 1 55 0 (by decide)),⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩,⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩,⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩,⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩,⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 25 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩,⟨(m.pairC 14 0 41 0 (by decide)),⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩,⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 25 0 (by decide)),(m.pairC 22 0 28 0 (by decide))⟩,⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩,⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩,⟨(m.pairC 22 0 62 0 (by decide)),⟨(m.pairC 25 0 28 0 (by decide)),(m.pairC 25 0 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 25 0 38 1 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩,⟨(m.pairC 25 0 47 0 (by decide)),(m.pairC 25 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 55 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩,⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 38 0 (by decide)),(m.pairC 28 0 38 1 (by decide))⟩,⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 55 0 (by decide))⟩,⟨(m.pairC 28 0 59 0 (by decide)),⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩,⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩,⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩,⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩,⟨(m.pairC 41 0 49 0 (by decide)),⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩,⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100441601,5100507138,9395474435,36243148804,37316890629,39464374278,43759341575,39464439816,43759407113,39464570890,43759538187,43759800332,28589718409230,81366276542479,46182978195472,151736094461969,81369497767954,327691245096979,362875617185812,433244361363477,362876690927638,433245435105303,362878838411288,433247582588953,433251877556250,50583172648989,59379265671198,59379802542111,112157434417184,332092513292321,340888606314530,464033908625443,340889143185444,464034445496357,393666775060518,464035519238183,367281180872744,376077273894953,499222576205866,376077810765867,393669996810284,499223113076781,499224186818606,27651248175,19596021808,23354118193,27649085490,55572729908,57720213557,62015180854,53959954487,57720410168,62015377465,62015639610,57718050875,62013018172,230917039886398,230919187501119,230917037920320,459649822396481,477242008440898,512426380529731,442056560644164,477244156055621,512428528144454,512430675628103,477242006474824,512426378563657,398961164933269543421546571,55572861004,58794086477,63089053774,55033827407,63089119312,63089512529,63086891090,34536232497912903700564,178141555494997,204530908565590,239715280654423,178141553659992,204529834561625,239718501879898,204529832726619,459650896138332,486040249208925,459650894303326,486039175204959,521223547293792,450852653797473,521227842523234,486039173369955,521223545458788,21745864806,25503961192,29798928490,21206896748,56109797486,59867893872,64162861170,55570829428,32174977212080062009461,477245766996086,490440443531383,543217001664632,477245765030009,490439906529402,472846644777083,490439904563324,543216462696573,208932176760958,204533591281791,490441517404288,486042933760129,552014168559746,486042931925123,490440980271236,552014705430661,490440978436230,481642737930375,34536448719079703908488,244119770468489,230925091967114,261713567125643,244119231500428,512434434576525,525629111111822,512434432610447,525628574109840,508035312357521,543222907768978,525628572143763,543220758188180,244120844341397,244120305373334,525630184984727,521231601340568,552018464051353,521231599505562,525629647851675,525629646016668,516831405510813,552017925083294,31947657375,33021399200,31408623777,33021464738,31947067555,31945494692,33020809381,33020285094,33019236519,66311590057,67385331882,65774129323,65773605036,65772556461,67385397422,66311000239,66310475952,66309427377,67384742066,67384217779,67383169204,60941766837,60940718262,56645750967,302267762492004626020765880,274909317206201,274909316681914,257312835670203,556419732115644,547622564827325,547622564303038,547622563254463,556418657849536,556418657325249,556418656276674,538822176313539,538822175264964,538817880297669,279307900653766,279307900129479,279307899080904,560817778692297,547623101763786,547623101239499,547623100190924,560817240772814,560817239724239,543220758712528,543216463745233,279309511921874,274910928015571,274910927491284,274910926442709,279308974002390,279308972953815,270508584964312,560818852565209,556420268658906,556420268134619,556420267086044,560818315170013,560818314645726,560818313597151,552017925607648,552013630640353,218839483159155665702949092,379611858025047785011482854,2317670402008590994683928187113,35421892403824187412716,2416686261896018120986900336877,2505885644570463920013420826862,25962752021863400147132925538177263,218841106616742743149580531,2476109802223759511185823535350,27451673835331179581689,275658258667057333818495227,295005647204103767823323390,25962752021863695240977312612389119,311907879299243541086212353,23909610725211147211010,2416152836,4026765574,6174249223,10469216520,36780085514,38390698252,40538181902,44833149200,3490025746,4026896660,7248122134,11543089432,37853958426,38390829340,41612054814,45907022112,129757137703201,129756063437090,129756062912803,402469848453412,411265941475621,398071264547110,398071264022823,411266478346536,402469311058217,402469310533930,411265404080427,411265403556140,391704363136410020340699437,31289353326164871090478,33650536567599693697327,33650680682787769553200,394124871286943072905269553,33945864629959086248242,200133935993139,472847183614260,481643276636469,468448598135094,481643813507383,472846644646200,481642737668409,508035851194682,516831944216891,503637265715516,516832481087805,508035312226622,516831405248831,25962752060549764262585005237047617,2357267556681259372349974155586,110874169667,86178107716,26714110299565811962182,37635807919851809476938,379619974628471217820340556,379620269776376397173166414,93181881081063554290827707446968378520659747344721,257527913381994995692802387,2079954478262363281442927645012,276870726549865660946780502,111947911512,110876397913,114094936410,4209126706414113260082641113435,461828554846805744978694493,2476177510334555939557612818782,494455678061052546466845024,116243075425,301056917940763964056211811,20852783344124462227777016631529828,291385511383846930658562406,36750364204313750999400,228513546299462681098326378,461828554846805749273661804,295010370147117758516138350,278084965896596592349352304,33650536567599694778737,3268312835528038054057002471795,291386101679666085457367413,110874038646,2436495720376259463441191375223,297423793991242605182685560,308311653576219430940381562,28042366043830084112764,229723062631056051436032381,30550979072081988686208,102284431745,3773395991840173693419877044610,696981374102783336584288512231770890441091,113021522308,110337495429,3119763651097492908273139454342,696979375635865440794415236090395668844935,478750269027835068952154504,484784271504135513069195658,102285480332,3819501137640591758,295004909280271238586569104,301050571450086497807700369,308304126367774272855937426,2525627403204806843238224007571,2198811231504886504404969623956,162185370026511246986551563982979010965,113022505366,27747218134252147839384,2466236504464184582819367489949,470287788290532664729211295,105505984928,98526663073,1938474340153056681989179226570437772317091,8600633083084023788327799076557221,67797605706495997883648211980384342441,301055294375075096216506796,3119739471842978618173023195567,102283776433,3773371812585659403319760785842,1992894264339822927009259099388007521128887,2416744297419774144189433156024,83086648552810605844948581005076337082,696981374102704108421036125896660724355516,302266581756288517379789245,111948763584,2466254643222392118589914288578,301056475002715806500065731,111950074308,37634727005355653272005,301050276302176920407773638,114095002055,295012731672674566863458760,1881880445346907620353327534537,15416443854578416448524870759256522,2466266734841771506305476989390,302259054529800367040696783,297430878405763610013012432,2466237713242430244858865783249,3169281252668854067275066937810,2436495720376259463441191571923,2466273982050450724810612576724,36749283289814641971671,302259202175839138057359833,308303240906033336071000538,37634654943360616010204,696981374102783336584288512231770889916894,302266581756288516842918367,304684728327017044555895265,37488324078818037895654,304685908918637764114682344,33650104160455031427562,36602664210315653419500,308312391481982579375968749,301058836456188620449812975,250274653576205597506572786,3773395991840173693417729036791,70456386216624323759461067773664432635,3729382946543309309,3729382946277003775]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1330722635563882892687317305825909633120710477077781392733081310792628485010678007509223809230631304111686436534178294749025800644592913064663568531439307262144355147646309113437756163548010554461324120737100356901084638887748896072786938551061879688899429280978425899321376679332537051223960585484281942488674991525770258878163164544843831729224707828262184254051450827156664511933267139063741765882228785186925444039858778644828988977573991605775367956025383042223643818162337711319746292996198517549332994397114125397164657079476923592852973498519927896218090815104151881852635192283359995431555634950281645287956787918199229268387312970115599454778611551883081879073310710630132223359305690808519763555646181128035565003878707820221153812833444950790224167675277642611794810152148348812887797601882010731107628113663779428607858192807623447787065367674752504090458713061325076122371351903061304894924494039665863122012911763771319531741487408696919379249521389119834047643529528987463526094132750874180282691364961476152193183954172696659645215725082041035667311967868387474468905157341595437578572355723924700499224357337849712384913982047843417585560988537258307130394291266309442141252575173187813537382214693756575690064664797844442014999094528778827605191364683993273345770247794626862837442772074995880812409043245253693152927868853233121986576675604878977469128179234005261848377998365380087087596202029996278753107043649977431903594467827799711606642744096692120771042406990530327656733842390321044205644009446182187455588502420365651984811457263463170831371375744357506425881257403299605940160311401523767815076862867286332861490123700866891416214890622061992152677939427694816444370332257205560258564428369318803312469209662042824976916535092770823312022918005901746723958904420632571475856813172936099890544367621347886786883951065356640756201172030611508847470931074138048351554723845737485136059577356248500051837486358567948156306107590362706901243594765727873512059903772188837419424259005295634449735791086415447527895717237647431266628338332556400642299617447350626952465938573660798930002175133897958130243305421327839429311478814686804309682024646337184203337701116998919494417121748672817164672701644497691817324823308560503503542133497487766113494365447209360708672601126571827696520982572888162105197211263193519469200894308057526312568097754419384588162653561826060839804886584227422702675805902194581948522902450241039978127807493132129699157686070131312802720223964053561489600787826468410367735532242523636154134701263056694363144128175769372225945574112759344527487354438630108798362844800004987376500875827880086140841521366059311698749964134451759505881825878799816332535725160067712926035995494182661698113848154394715235896102133328330516692554243469536577784210565094618433342262311750150408682887052123221456070157417123464624477025295846198833436889437809034412817016706054007507181904207966191767495531306189084261913957404527038024394639174835924473486489248690764507381891378614952658002112204142845639342337275880534075477369775009418612045523622187609001507345176247012141080634359143926327998065473120926017040066149606919110470220360194717801765480102888707615198736355669426198768465424322483947854144469520765409921664178056383918572482442819712069887553548773321522220515074545018082272580936139621094328330159895777425696032833014973935495818748296137950577487819088847636505075500607583495815495888432539201821173126130628527342497317239444772818929462277490022315968172647792596393580925315310716302138101839777847973394008813686150440870504502329342134944284498311185836408421806659955450878785705878181367704742108697895458589504093364243264693081656757517576154751329514671870145337671418186351261750723604983965395437069773345556801100943806742320101605404202396904241935876632758339095825733185560453171962319494481590572080375306075919183621068347075679333922622412715593067624052137098905307613742355837491112980380984713436161521238296104766207292634856816656511705955907365706048506234017690075325482373324557241428053800380017038811751316292923700259925218878805729581628976261367991266810471616567669608148612856784767434813909010575194362052331939385988773572635064913111586569560509814270881575531805270468048328251025217809458761284746557587488329132866195685378)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [115170382344,94768239113,461828554846790351815905806,287752387290192786956325391,2436528362258832773967503987217,479948568225676996370371091,4288379048182891887777912721944,165508439986256928292328162179840643616,30551104963943676744226,479958604479581744309408292,400169500385016218778800677,70457359891139638563532955323616924200,110873776681,115168023082,2832560357779561272978568679987,25475914766627096899847914417197620,308312981777792938081489461,302259497341767518455140920,295005647204108173386584633,37635771961429442105915,696981374102783355927101626065835537732158,2436488466673677722497690833471,195868859424670205243167297,276871759909884336914338371,116242879044,3763492480676610742045980365393,3773347633478683026015574561364,2416716485631858351272060949078,2436495720376259463445486867031,696982703574088768684406086027454928884321,2050247543801734959974629413475,3367345621852282965716307153508,25962752021863695313052498836361830,301050571432061101766021736,25962752060549764298615998862889581,2436488466673677724694029636206,253892933046530587658666959617190629999,102821302896,696979375635865440794415236090395400508018,3783299521305122770042350047901,2080014525801965732134944946546010033033886,4288379048182891887775764714154,301058541308290038167605931,32027223089113253712557,3109780340941191465814249509624,3763492480381300654491941311227,25962752096817538850997489246409469,111947453216,3179160593728676871368181158690,252573522529357672769500094099646976804,162184964378319173067663356096038966114,11463955188138111480087461565258477619207639909,113021064038,86177518439,250274653576205598311682944,2069087617123483328227234360846939091014537,138854119501623915422048925133660362528419682358161,6302376021042880110735875800799262859137245730382420153261,137590514007596997891174689626909873075,30551104963943677268921,36749337333016075899836,3109852885197285618142229107645,4540083671331083202,2466242553816604007516521403331,64283824146380653901789219569447303363747257069115084106929094,37931100034779116475343,295010370093037178250171344,30831312847507912341598597537469393,28383378299917464124011118536105574183158003495767995403133784233977615350,422944692965581158249193208148118886505521967147668393216273486846,9318342221475877499578375274647168138909166571138426770431]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 90257744785949223495962053498392688212396829758824193355351811867387118119840196604758753683621483970203995232578474627915370115573481704071528714021148114336775590399070444568311681941677595007591985908643321836670328907428368498734666473559377503151117552949420778086898363327399207442884972048844142667868158288111699723627887047128705119890337028735002180489372157427310958517897247362077731660889401646776819109078542416966265167464621672867981922390932871529123205209159281521267425499492085675503460204338924814178956448660996209112672578425777101679515824152328793806133756889507017278707073257520396788580167685170967187011057858774841467575670204755673889387754553500415368958954094120668437835275208310401801809968870168386084982127691657764884425335141539591082345155954434681168968936281788053416802770779603043639079322576294286236945041904862160160364491990678118235552321762688183333540511597806118154791377013503842969836005030756134246183873009229607769089307702814011609234835585953196290383080339243736466164870686663701536944247128600503014395785290775313576790059368640767275934643232901982320750756864503070331120333752410839313278416025422475641655835928659886039344856293103518680477139179142759371826543017752510313123438763415458844379115042506808133064994634911373499457712499068719973097577645906934837499059961539749154292260221211502045134884111131052790187886722665258589274360505881366492188197517614685562545016305091373810516401251823242071554317062542188184136841042412845339414148970284012092014595710581369108005372434618328638470860907359770113160960280400662937364477579674640314310511055796963714646807362739934958487480261767808452620061644685704201837924231708959162085189008285405981147484027381184804430607469563498550805568772888608950926900597838166279542713171537091535431986733584817732633419901953681858253781879407788494501993644446616745763604544889909522095226837754411612626287917292577993750450657413480250114591502422627938974941925005910759838817481144526286755275837555234791278227429227234383538087964446092058777342472689677580157237360596136963086145669764440280768057921938281567042213321744583096942344716278240555345095474333216946559518758880851173896975147284725853175500958537272567762091563252856627669048166881754080241326720786630970237613744160810990766592653704372382262605844155429782654462071729132992043177300523176246290983511146537417921784880492065138133922147993903593889995117561957116332127922677300119303989044649711383082521161795148033127215270068214468335885130012543832506622990243363241837300203750463702132961762756895092222866201115868824499068573589087344854858860350972435436236040722471125179706108859649405994005897771959502729155005633356759264265330022989199277178817140120918331907026607628046088284256186495232448993073814144975931506331776965888838961506330479364214152608704628169276218969696816873258148847165242742063550877553992321384087664022009534631528009257718270380446792022760647985323470267411530183575488747890475415128904439849300340219745110187178310810199521598388662421425726)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [257527470516024240295744686,114094019829,305894981663805400258057462,113020540151,86176994552,110873253113,86177191162,3179143669062061910572315120891,305885979634672033417991420,295005647186089369313842429,3793203032468739777818263033086,302259497341767517918795007,461828554846790343225611520,2416716485041508486718147040513,1822468994867658184605565195522,37339633152170875229444,24583548243775866126092999677252875,696967412583903376551116235834102146798861,2436488466673677744486849549582,2466199027616526871086307972368,769322779111442630179033326127479121683430977282381078,36749283289818937464089,232515972694485141165202266017313166967511216770114206861370401862779078055197,34831632655246777521439,25475944477188039748974511996179744,111949288737,2466271563903663596975080740130,156867484428278604078075700368811660582,3624823851101936661010415195431,297428516934256594264888617,696981374102783355927101626065837685216555,252695751842387430690395437,2436545287220325404174139561262,30830530401702795198825277953578287,3783299521305122770042350179632,32470161148251430589746,25962752021863695096846731642180915,30992789678531565876407674893997364,379620269776376397172643125,3783299521304906568672933287224,26043881735241000870702729293337921,85080896283817780883480220993607144770,11330128950169420149906244120977724748571055428,138253991942917700901246200487795955015,3397361406975901350494770061305938956509518218299794230048484991407464,414712147810855180853241985112982291653673880855689374680998712689,696981372398555814073007249196632555656564,11330118072441123133301124215613253710454396280,6302337111485547691778454354318231650404701990045686568401,116241962450,302259497323739922316563924,85080896283814154106021368309990036949,6106022021000711980665077960167174823942395885284387427804,270821816563995768230221277,1904765420338048582871073357530363421727167439339097239937477431719075436874044925,85080896283817780883480212197514122751]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 385706114513176466461783431980872594980707602309648023484356028581635671485453737574906606892454733892276287797830943883523030318506039374164015525609804563814835554652284759938611336659465012449286665604298429117422922649168658066485886942099730215619968358101913110897485497401982243004394589803665245863535213304898658835733343133956588144071035827320681009331425793417415641418642782716944761981655416248223173763327444628588178482497343023967733820020662781851873675800806902422899661163047126841080475441232407044693974626006328671869368031506871459484236218451620770451138471861161321563205567781570225986682100103190502964932369110532123678602846353101611014862974554981419586198370620100626558394404912691357916267141307046857699079983410598625560820393235667859859911158648760173309827227966317995670702833856453717389955054482980652771276776733907145033393464477879730338869741040773574816185525021402187344972574219370616742161826596839225184820664709935266710623555440997998350766889209645345532395318693891036337842020010062036988202926595801358791363357925922101875873855050637904837863434379584476808867564282566236910045812447778413469024315532898013299523153635042479138399098986385889695043669010471075034873455438148493764192426127940168697737228667840961332149796761170556097865341320219743358855272043329927258729317291289783578253826155998750296897903769380165965808332743666152977925881493454795835724611711117862461134125933097731156224451208160592938095261119332924006769171700721821839607248954281829079297639667079093022585873531840262272886045428555787304837253433959643123365291698314046608040376567860511973256544000828863020869613590880638172290618145973265405979108268208595014576190186806223507632945704601852768391486081195628565000041057527392274410628031016788611927076238740411523804199802426785056099822976795701504365004092835846274509560460796231382579338637313409902564163373645546138992442495404907142737090401677460667005561687610369452124827249062896977552358838477615786795976090260342439997823471480165153933172469724488781543180620448106953149790403313429342835396993037520174061829252005388625647220786923362339917104717371875710173713892089868822020990066892460896262168598944136678538729330571191713805833278706166965908237063455959361815889088099389500472430905487333558061608482451629217052389208860247552627587653715261009842962630382008679181091381040684772490078324759018327796142231303072568459528093910832110896229940338967411350028906720517943295127465172750550254210109668653810181850168398856493073883005510381033584554852237498154435291324727319152147499899401916338453991725762369526026268928915137037535238121897817779508830743807743900087839856078558311185888899250937036488473334220620010775713304518999705363280189998210077046329985095829459207856093483959379176549447049991485419282593744693605111276354766381872932412245373842005888398502485684699488089028904955527499577671306752)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [11330150730907147903181079013224101814379779603,38633489355135462009553303079627802384077203877686474007472923073500785883283852214177152893749444324374252230189,85080896283817780883372101615322371633,3464746467317030595225624156685065522922424361330089228888520726025886,2436495720376259463439580763811,23909826915584906827431,297423793991242611088889512,37487134778853996598956,33649779844097590302383,35420667275173707650737,36601258895891119216307,20284846164662158320711406885869238,23909718829193849738936,2476109802223759500190170060473,696982702356688631741398027796764844824250,166172485690399667443894345174160053952,696982703574168056086794574960264980993729,34684040540910610683587,33059484033738884519621,288967363785980987213878983,3773371812585659403318149387976,1361288325845743537990507529104133618472649,23909772878986988361418,32321614270791040505548,37191986873674107360975,25962752021863695313034906650056403,696970071039894946381681397786508253992664,156867403239209395441178988403123951327,37191554706249824999149,34240472037204135483119,102822352625,3773395996563116707419159271154,3763492480676610709047746139891,301058836672403184003356404,32026394321216353146614,165508845783011474051887919428822177527,25962752021863695313034906650318590,37486702611429177890560,158857918561147557048550592048590427905,459410703171527897864083203,9991746614346572164054363013104948250873403167,22717170368644487329783666496935715,85080896402675740690495679971961870124,680637185043761743939122031412482794526509,24015412928616427339378711030011694,210650096543887342189277268970069259641913042554592527318759184203,28383405299362669407955745768457406324653269803422481993561648907374434124,2416724952245188739340851320654,28383405284550114598567249729317183196555141895463594333063204372527060942,5709671416650001142840272022768066078206072783,696981374102595161235836397127582000617424,8578357879243879303044117870709826259058339386162198430189090449206036544145042453679135223846911]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 45169926484338871826253856179685453891329041727527116595030671040596131639841912881498874140524716365194915947674094981475754308181131856561871752155132795677632842834019012003739512240106393654591694493421422126009785175231507908242451153246638461799627746085211642753716139202501637121689141256917994667330250828462299837618623847872299874384177557992933493532924180321897041719199833409210910060212636983647042393232595601126707985437344704978621488418382066389810573623444365858943117804771853690982549173305152990428491323454372345386518887002802962674144137468016160398169302308723819529523130843847125963090589923825887535554093320287437395561501607458726404821197338740749253378445453623797087973721455665473916287658375192043317217254911923373812350452586719015583305636900763799550847185766733461490512531099528419294193239391049519781377941272994452866252811110399389873424063198432801357755063176438576080966177488206118290976894112820501011513710011853179724418420560707456976340257706706327317652564347721384644557863720063860700579883654522452501115113270328409480755883269358748411945626913740392018116534008415079790536743113696221873118380806581787064791878059103114612884350847966104921446665940591901893575153031190272268747182980772928373496448632713112334333317285539306855318568590947149925435649330517150159274562255059134339841409235710641506655985037762022047129425060234938991034329775407773689536496553441840051514283188290947058282068267783672069423498457185694694749292676723853164193840427438975207576047036604273494397932399105142370041964358920341534565639558476979136181903631916346666125657283107402107156772544820451240509687806983430313475290741585203893187606951658928964227757502083895833625421510708046908559060967870930372466292232822690981298421664384923255066056075635229586444020840201089173511460618455564062318610391338621260435330202426801414103986840095655199182380459337369532183427241904024572859420571256796318359449215737677733134102719043749313387329176416303751357462999331503288683893104437376973346441621615841403863747219120672718739166687735214284630282454504896273978748237227432901303544219326567966842670437571391547747739069615188748184244548849606875696890476607574363682987873188989902758352277625300390782738842660848619546672810098207441053151686818436510423560691955155331610196614559434593983066494181113951266193707355280438388831628897227682140056511796112685868963360033910640406172087393274688433831403928710853930308866955372359804854695157002755126951352405454659401604853383989209921792955731473225723402499080989281851585296503848248178424194978124066178283540206544989735903669651603550469909947671279422615672912649102973746081013815650096269839006274175944230645294449860043397952850908468327441572256591411612182069340686268704668959543583945960320090211985184604143184628507882086053325845117135474993694816006551343130581831701187263159950566268972414296404462037690991151525444317429683276809513458708427032042000475322256062151656189)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [25962752094399687247816819125557256,3464762923568592079968513691078314093602125652325904303144529858271241,422945697007586746081098858067675930577848749928774333128455886903,422945697007586747542600495398578848781533582645057352784388429880,3464771153100419091149797223396729422242787637865404385125825497667641,3464748115835626727114748905509307281406531623506332260007149266933818,422944693235270431290921267247589710796600447674101995723325052988,422945898438803625533627923719158966668552339326347332817951529021,422940876193427025596837218319983883078731648394053211128295462974,422942884865967385019773875598738978515273371645691521415512987711,422939670965385880436945085530213693050997329991526544951145797696,3464749760134857897520693209097875985252658337795506334675744880203841,3464762924171316467169030448851336444056698199682431403314651669076034,422945697007586747543581777204590382762211341386294939118778325059,3464731657776627792386271647440481093895032044212449223986947652720708,3464762925577485335610262356837488207929058916202992978724225438062661,3464762923568592079976186976229275030569013515973103340973966748424263,3763492480381408751883483224137,3464771152899183910957916226723288964423195470901483393550134618757344,32174472690159508330721,34535655966782998517986,33945143970446965807331,34535439789602838223076,27451890065298370402534,34535655962384952006887,29517817271173190392040,31583672463447323908329,24795162540335207422186,29517817253581004347627,302259202175839138057459948,340930363327552033328273645,442483380261475680100227310,336094070185633119124134127,319167042135229309839874288,355439244482743809409620209,305885389230775280165755122,257528946796054668970465523,297422908529495076428683508,308303240906033340366493941,279289906697023172663089398,28383230033379251339171312824662416890577381351906916557896651550535588098,297423793973223807016081668,3109856503562975099229216086277,236630168396478300677392952305434892550,493256788495342665231177991,493257378863210619048630536,4090301392622498481251604568330,115168221451,113023031564,475123491568991181428037902,106578549007,106579532048,484794307758040261008234770,484794898125908214825687316,109799381269,109798988054,422941679662461129174889641388640600172274060742645755149145741591,422941679662461129174889641388639951135166743889192188837104589080,422941679662461129174889641388638815320228939395648447791032572185,422941679662461129174889641392628446418905637574720567907997063450,422941679662461129174889641388639464357336256249102014103073724699,422941679662461129174889641388639626616613085462465405681084012828,422941679662461129174889641397945358402045301066335796149118441757,422941679662461129174889641388637760555644565562412684114267445534,422941679662461129174889641388638977579505768609011839369042860319,422941679662461129174889641403926884383077422494402927920379992355,422941679662461129174889641388637760555682044181408230873626450212,422944492049255832994324576855562519918015607695219149693256603941,3464767860885733068713675553477498392895001627825070909108187160254758,30255578934535570725159,34682797512225863113000,4863988760683452715,4863953572553267502,51628377710591225233589766493326490733699721867700318698871089,51628377710591224519960466982493842587188149274487950393874740,32470161148247404026166,28383351367950602608002158686907327878247432051137789789811936393666894138,2416677798529620899475105159484,290167876593017188353743165,3464721778320697893795805373046076806793000880720215886654874636392769,166173459780896683451945461498086234434,291385954105665107338074435,422940876193427025596837218326631889039339763712251249576815499591,295012731618624756815862088,28383135670273902542219956308757284446331810204884305641647602834837739851,3464721782338263710739563929179788227948135891146202229991610965170509,25962752096817538851023880478267726,2416735833167861145145346496847,1047163324318717497426732377431655179072960617443505369882159710753262794592900783689876511058,2416739461273719756116578146643,4576066273292425557,3464749760938326919651649848506191923891412362172896505011125189744983,3464738239794538255279850867071428148264756826712237708095576385395032,20447046011897116604632826269276506,308312981777792936201656667,3179136414621700494063995328860,459424427603199320989243741,30831778316589461103425851427264864,1904759990927122888427721942687493924276826538568090626669955787261478678892648801,270825064199759061132024163,504140958497269177328212324,3464749760938326919651649848506187935396128623279210976632054297270630,37192960029468036307304,286545674791597047582169450,167502525477800362327216208234809530733,27451007124446385707374,232514647330000680021370085065897233252323627175928290716051845925782523091312,295011698492852656843921778,34683139858365310703988,302267467019816075650636152,85080896283773049742458534008039086457,2416739461273719753907621894524,2545499734240176183113789086078,232514647329971055716274678147195020135473172464552712609976295086680483699071,422945898536883341610546447984996013480218545187547960504629467521,2476109802223759500195002423682,308312391481982578569746819,127827554252944273343716379314051950912784608748569837688775381630556467271076076839639429,2773168248785530329362929949062,2436525944407211570107343935879,264782796933714012697237897,2060145019929785945975989377418,34978377824552296487307,3464772800814736902567642550745909162932069654913934903126679295498636,270826835087190140470204815,290175256011325970941254033,166173297343346817027320409715485776274,696981374102783355927101626065837685741971,308312391481967185406957972,1399406601462274136352246328366729336625561,443691420259010822885677466,1743228743095269751715900168603,31583672470044662274460,696982703574019444042058530777271878261151,3763492480381300674281539541410,2436545287220307378776486648227,680636517184281176642360187802761217317285,422939670965394859903004846597743136490609538834399311000689842598,3464721778320697911754737492568213195881510836013001072038723671955881,51628377710591225501313043750086977733291361508924051833100716,163513705180270131314024230653755333037,34535493832798366833070,36306615475246240864688,422942282509444977978286667753157041697184432677715048882636724658,3109858921414632362678089488819,19148892559436573398894741836929460,2832520458062155433599218325942,295010370147122172668811703,422939670965385872398284530683062222563074776196677215364953545144,3464721782740194408179613930050574704610022195196819747730551227685305,37045314008291889781179,2238421686427551918456736684476,295012731672674566862412221,2416724951802412882353000192446,2297893588806168727225953851839,1388516896887678726222996641882120607734211,232513542969675729224616742262030865017494877165639723270208688973329273330116,28383000808003960835676725727060788078932784530145407650803339385096772039,27452052210267646138825,36455018197933184129483,1904761801062291294081046012595628949054699188725412094654544251233736814094064077,51628941764737447369729292442972178639852409265753635567835599,27451889966313866500561,34831632655242214119891,25962752096817538851017280992877013,3464731657776627795381254279295807595670251705931730753993110660717014,35126023839124121131481,29518339723916216670682,302259054529800367040797147,696979375635865440794415236090394057906653,2476109802076023400422259464670,25962752060549764262578405214034400,3109856503562993133419739552225,28042438110221288937955,27156489905753658497510,227305653569578170133060071,1904769039061706615371253923901257286883545821457977505753611253615123357777140200,168822178809387606603971444087015479786,31879811277092125317612,37192905966481298561518,264782796933714014039349744,736385646435851453441022134830014390995975022057888247,259947093583189105867266553,1904769037846931848594209838883470696658102167355429353693862159648511809354078714,2436561009897618968197820127740,123626479682905264308842688850356738558,290175845820747581702445567]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 9086273613758566756058740480197038064620818687328605598529515906595338546450511674230338382426770912554871528472583004327843868855433557756957305830646941369946005030085735090024382612814301646008322102985265067832119704970683274125238901699666278866454029934673059516064910431963444804530803551682737071440620727445329465226313498722035006878765035327290542503027300098607062767423574682784802107352344553686007814649201289817974528771436015442884017239781667434605883411578863814113408555879186450085451459131164772947849653831482675673091636740754395375770998310061907521487128140652218916831428353157871762837792158902286286691436715695890608460524957520455229880431669903147640204136190801241330254588870345993000085318091097260389769152968693859856445305377596614135732110594158807831058978726166503117076008218818422582692051680939252784432547858661960647329621841947452567837252276726965966045181379337948069478966578400337699758387340909526379219908196932033853482047798333899143377975111107590152715251717188885822802419631492835878102178690598159110242731271989905529148110726359158897482335094636311548630012283005620272968312958520919982169546080975890426160498380786577855485917676739829812799426406571676068958797892164601937381053125175024905215895979506994960923849911607593165524847993014690434579100898717601337984682685453633274510039056659056501513189891602757441522708527019318281609099244432829291038400023735624501779146583523101094790652796053932269282841292028155389758460812780728619994515765085826618787882991192377596753521825249199119679830464708250041924210730075193098890569000196467760646004503451201435558154141183398449768752638643322817373184029982561132817367245916954027155140979989492734955105423927008801722190727954568205664348278054192723947702540157503239449931133523757971712427370223250705568377386115344852335264030802717605455968209241040822443109900502807060346014189367860703305319131273543060195587813044165227547057555728125365254627348345993680446049907494401733590564100630926740840607280708413453675431686099778428752015878091296850142795753246148476446282385391346371102126451567999305445780867861745844842589769035587293186939562039466866557685985629527887875572764083365351831162378497295006218885284874278765828783816328532330146784493442534267024610975515197775114368644182805423396930145127246867966659379157476507793268025182123465568298239950516722054671919118094257281061671790583957186132155421151426553312157917327053003814565151278480537971028324152332734522425306267220579160855116477819931092282124304773318649809148449442718070950795151108687646727103320326189138212633003728553628050927320568779232193252978717810866739897149255713502958495684653589679047797131596718534264954874107722572827321312635421074877034490947341369521837755213334145897933141418453546742068222716035085592650298483191774747723275882093387643922293108705868829163044950158256653993926098865521620563386719160884430524497233389424951358452689320275058117426614924045437454874259829026259248993942812468604476317257938082312081752031866201595682065569066783150617410344445858016338743071129808360482266617954885036993469901689445221386166879834247827491799435065260046263383989198499882426207164874064140709971979886273167347232947987437509827016190721245178618906785478382514190593156783990480577349196571304894301923599845189476407166682264618843169377140229348608268891115888410876759216431564122941163620034600229974678792187830728490593170017933824080146802253259327728424344221)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3109856503120091105275994413568,19311171596153290128352630305921539,1904758181675863355095705584820738959565190375899295315966288826526819594475018758,301058541308287839143500296,307098446706524521676904971,307090477604956506113710605,36602375944750834129426,34093618750726335109652,305895130084535885419649558,422939670205163319305998229073268050009750989396716505635226524183,20852842772501821809555395412171288,2436487257009826217531498338842,102820190747,4143813095423580700,25962752060549764298589608973474333,273244834714925284021344798,422939670965385879340818857532036504398233705454314280209196390943,696981372966780223431342817348940668377635,3423140386208717349,232516304059174816166236888037838545133312699455861831237438168320487365417515,3464762925778352591142636141280233470607598421992385996401264254917165,15416493386690639870343116580035121,261155133526676654541412915,222466703393909317098969653,23204334450932379557535878146890295,74445774203715787254945616538280204856,493260478438632557954406970,2416716488878863639194500733499,2416716488878863553430177356348,33059411797997385456190,5709671416650001251754816520731342320740637248,276870726549892051369925186,257528946742000473762339396,3763492480676610709049088318021,34535439789602838321734,85080895838114635599865756829499791944,2386991415807583766335438625354,19797493857452180447155474391046734,3109856504005751019983640271441,2387036148129485328603557599831,24339485793635942417332290862619225,36749337333015270103642,422945697007586746081098858067011154320679462778959038020305427147,25962752060549764298615998326020836,51628377710591225099779849454394983976837271880717869050108807,3464721778320697857876114167752163596450625990576175391074410468088713,217632326569434120623266698,2416735833167915194939288624013,1904773562742534365252619182583840784112792196411878620511495091147068479950953359,1904773562742386080608230193924454512718071016642974713432269463512126911973038993,24015403015424706445376282373135250,11151712112846314364934975364545932863846325141,37635789863667294772121,36306507388855183973275,297428369414349415783275421,2436557382677474330519436204958,297423794045288006176938911,1361275700532760972760074446187065226435491,9087618902005669670419954672147365,2466271568626570575564973415334,302264220284781517201021863,34979170576848733150120,25680714304861597834154,362686601186334227162307500,3464762924171193837586168984710819221691433770879601285288047684754350,28383337859998669288244399870164773034631246358587251328065165196784442290,305893063778893483495562164,85080490189924980418096507144166087605,28383337887976264426637489056548751210155274766624943208294847573736168374,15603949481101195177890226254168208105392938422934070082916976484739484935501801987002,34535601934582855080892,295005647204103770776640445,28383000850788083662305743960770689268662287785151098578095691580505463743,270826097397764715659140033,2387036154918913922263687666627,74445774203715786664649797383481400261,36749301299813494135751,24014927624686742370886763183381449,257528356446190115056557002,22717170344465970757331703403486156,264782501767774641478081486,3464769507796679955682881679681229538192244956946203275089450399308752,25962752021863400147132925269547985,24015373314535170207209913720806355,15603905025986841641469216346444168153718324526471083994934482278196493162561315675092,297422908529501671079779285,247858867972308196580269015,2436545286334863663240038783960,32027367213097422035929,2525695103493445145635467238364,217629079942488143663766493,1904773562521570637431335397906855013631624910949086255329362075462524827157273566,127827189972884205512127566975465098011154950781308864485649670113711757412227927849704417,275662981718212695444560866,27894846077250054003684,3464748115835626709144124371409772558876000940593464254695685133048806,4090301392622498481252409875431,253908023169185270478725872963636599785,33797822254624552360939,276871759909884328860097516,295005647150023189973277678,299847400960540079474613232,37634727000954654071797,20284826335851861729320266833140726,37634654943364911504375,19797959322906951497886674156919800,37192960029470452227066,32174977212080062176251,308303831273912289031691261,1361285002775744161299145466217311545138175]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 6758988447912384651297147489732423553833413517334783319845988321998068337731506563362875816070015057450285225713692415887789421038884087373739553398437854382905430882445570974002796764007257076564017887434860781650533654370245104298280772569921371465331594822675287835040591957622754195994963232464950838744255182657457430412751355049859293867753461521668988043617029246484058389536608642446358024568930221538283397577443863500002346618533923662435810207390800106441395362430884797280425531987309900592730783792527423964132455064273636986685175123345972713801720313860206355711463806596016913338345715118075741157310332756211813322222961982345433299932599893920533293422133584106773380818482449748015751655458754372832909725324129857946681593910833316801889788786933111014320287256698459014663526347193947794190806148083022457276395484966818134779838482826044172162998357487187046677504944810292331363971014401739377464837296456444886171024185009507356734667370422621925349816048277724292551215203266604400820851079238596058522355129123848530816225598676655804020813658871534619748053415818751403930580730942337953142172870169147071540184443603085768092652869994544982300441324047030998335567486922251844964979948795821083040754800665903781581621764146761183977911095001702881893793293870425473606042794934576884833304814774981119378345274000843531777502660814138049945956628635179768216038315808435055357045577132963963481656869521300311781660544638234716414690499037745920243437385507970866639640789341244369982260656943353430370404559197476788858022782109563330030673421538962513039653584404752128639289824069572848423528081752886993075100252767169816640586041418591663852768423308846218952406141023865430693164382769640830169579965784689545806009133044113785539073413711482565801776169623842312031707804258541242598443620743849669881396535285423508198236314440254597933010980181462070983643225897452418456381937155963677578320647446436408676868462947122213488985093111053058215702322200703042453969843907179668856935256877509171210601196003515496169960465664041173754876045326801262766547107680200000167903929645103434211141216752163881408667744956918284584559165183447243216472094024340349674756731698120333938126161064883481192891548246405644014819220680969030153376007215112383801480088942929675274432960871802361507602906214923815214130445613523324003177527334156576197535073344080593097662442677505882714498188951783707588218341618257178349597158175503411519060906166925179843864823705700682710180259268116158630826491610686466728634015042353406948386913580372733946174795661896011076501582968310807910380771018167474124786701228723077670028853212040314382960256637107432133241930961616592318546300718571069053030659261776473680447308667712103826704753552943366110535953873265468553319009949721210941306746699253731258575503375162671172453602617857288196219260809543807271591818277112720942286981100729312350296070331834454393284646790060293493043502295338985191427607083404511910520721356946211194192272972165740758445702943151884962378359484883960790310367239700297308267697265802611476136386442442272625213998396803879944423505245627433403288766046158932307222889788876444705948792682666103977754876306174202541087309427852297976765762491131758363119215638)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2525680596383591735890014739461,11062509097488693951017125307846814380531063816,33945143977044304174089,304682366351142062699191307,34535439789602838387724,3464721784548441132539454140658064728890137402796052065001696610098190,307104351286022945397316626,3297028587833334804,3549205980934085653,6302292200999905451244111003850827496786276763934961572886,4594082886394813463,3927605124642085912,37635645810052944600091,3464772798805745573205627299900578063364693312887111980107282233826333,37340443892473248226334,37340461887071689808927,3464749760536592408577402295970606521899541054267744613296410041654306,3464721778320697857876113766311527433545734365856176514809361903524899,37634745028553745964068,28383297448057268208642854737460266901393419047659325211260056246135168037,442483380261466868974722086,459410703171512495842434087,276876482798848542256012328,295004614078322860752018473,257532193801309606060923947,459410555597559907776633900,279289021235282238562311214,1881896165367509749794790808623,2971128636475674098945734384688,232515751609366795348348346959593149869126043495488062472057123462549362056241,1267792054142494204109090364470,10304553583165017528449757380320311,10304553583165017636569135665093688,20608176124192823071773857920719929,232514426474104413463831248147062861275047653307880788787048387037275406343226,15091123008167146522075523541244987,19960169089388443691848181800868925,166172891338591740477356867314714221630,85080896432375420415290347995272289343,170826001006506327374966314484598217792,169496691514600756586147933799960255553,83085512698250258351621328679371316290,232516304045701425855496849844293763759530153398661965235532351513020928498755,146232849007118906576016459992380611652,83085512351595613066579389929799949381,696981374102783355927101626057038639701062,127827554238110219836215090377607137911936891747446351311122979095608034678067047594597447,20203577843105996864890802501655628,2773168248785530329362929556560,3464769504380833113064494899049888359189940913385595303317644440902741,3179184782133857213492353768534,696982703574187846202461666431055875578968,696982703574088819461061451322748981091419,3464730012874843880274006583434995135003376297394793754128221138197596,28383000827751019859835799596148094196033386173026326755164504706761235549,307094609207254655270558815,19797890041790804217986280237177981,34536502762275232357502,253901135869125508853243018,308311653576219420471172236,1399410589795486789484453142734697555500175,1904778989392235739488553009542017590990234587723926288519589674021345071519898768,285340734711847580704873617,308308849382854663074552978,2436525943521749829174854392979,276871169560024181851692180,232516303910898401510629074309022900709669638089524258664681602200377324608661,295005647258153567937764502,263573280728146656814144664,160191284663678515975019082395018632346,28383000844207672591828354517524408511607598437080912190735760957809499293,17201464286141474253042658635291806,37634727007558166060191,25962752096817538851017276697386144,28383135660396857387255532920974536964245990599688989712843394768968752290,32322569069099636366500,33059411971728812842153,307103760557867022464097451,25680461966938727554221,28383000808003157145975237981859563159567874242408803727175502433184783539,3464721778320796000452107570967565829878918685426609328268558023400628,1904773560975417635178140154587000453134345254048407124326915370683964783470714037,37486918810581583502520,270825949751560991858007226,23319422911065019686076,290167876593017188353612989,163512407106055497606972960848680131774,232513542834856248026198785443574720294503831792771038662666865984853238488255,2941500285440398139889424538816,291385954105731089848114372,2416716485041508486718147173573,2832519253416520878227651763399,2971186667866800910915966475466,297422760703314519340653773,227305653569578170133159118,1822452069906255648387078724816,232516304045699780551806847027618607007942670474925327389880274109238529105106,2297839181240535336186712071379,304684285785520993186749653,279289021235262444668558551,10304424798714567805537474441616600,305885241656822690489343193,301050276284162521898818778,301050276356224514788039900,422939670965385872398284525237215123832274444909779689396381818077,232516966532480749770391530067274890711405101180063898408275664770949645737184,3842681952546502449131768650978,2525699947904559663630645042403,1904773560312418623448361442699176260115455373882085074918709514102808208072383719,2079960525695456534581293456617,3763492480380958365525756189930,305895130102515090966093036,257528946850100063522168097,295005499630151179220688186,28383337874810419991065684842610725539037407192207711515126519886376738182,15603905025986178952498518945045911759118070528931727533134079804973856802393637657993,461828554846766162560097675,1747775317402283200554601264791981019766160,3486306342124979222029353885073,2693850619857224027070871641491,3486193907448908450652113345941,17850382531872038398223483368840600,299836036667092439093517721,217627899927345770741669274,301050571432061099081244059,232516303749074537588894315869696201252355661593473277350640931520620306242972,301049538324314381729176989,295011698492852656839761310,1812555803146926324958976581023,3783299521305122741461758975393,2466271568626570575566047321506,33507749008363507558419750500408739,1611772690796739544946032941668494523768230,295010370147117773816503720,2198841455831238706829390716330,1904750943344854150021398730671641363217182298892274841866164307375101327335103917,15603867967993942345327427947027827191883631923285649076021028955600474204638066646448,2436495720228649482054496198065,11062498205793928542308084703341014574829968819,1904750941136173956497865365818021928937324897312502311355374798556465908898995636,5405892246433908442141637015254202705354223225103431466202747990318517,5500252059768935681422971568058798664969119939600122154211150272535990,5338492379766031842654969477536680880927297073064878719324528611040695,5405892246433908442141637015254229957611389934121230150527287636663736,5244132566431004603373634924732112173569567067585986715640665975168441,5298052459765305882962968954906151434916841356431067860602873195666874,5513732033102511001320305075602281228048771802793593756127162431315387,5351972353099607162552302985080163444006948936258350321240540769820092,1904750941136173956497865365829996011851998762992828041251480961311382597389131197,28383000808003156729010721532180423076381214448487393872953541249393892798,3464721778320697842896816593283732415382481721724585979836570843094463,1904750941136173956497865365830000396892183094286954309204959584826968602870750656,1904750941136173956498869898285052986930797822755372884618998003634563113304661441,2416720116099134412850043919810,165508845783010271029999256279255358916,15603719709787537051642033215865802462947428848243713140629776900616192881798259350982,56377825827973983313351,232514647329951307853266563471572629878483936918043629295540084764856375844296,212686864880023668691468349528762785226,308303093241988962637880779,27009276309283224034764,308312980876996044913450445,28558900526089675608296524681813455,2109703727635435256167126375889,164842446616102005132628977885848903124,85080896283817785163665322033730821591,2466273990020326920764349259224,31732093114755835895257,411052931922660649335397850,2456330563051509231603507011035,162184315222353895374032518914072780252,27156904261108635737566,232516303910895109496932889095824128608640010537855852196397703107855728385504,696981374102545643634264981916586035650017,290176585582277483904114146,1904773562742264734513727297668234653108825290113298750423107035392668524973268454,37635645818847963880935,2525695111019770718121760628200,3297028567968914921,20852842771290977060072776491048428,33059303885337755950575,257527913670236370182446576,5351972353099607162552302985080163444574925741893678818240407200210418,696967412583883564673603673563082477542899,26043574675326189664545827891846644,28383418780980302337063654901324081343398675700413514196572317945183477240,15603905025986841520139576888581679573930342471366423493967858682556777821114467229179,15603719709788310397769781127317350347966280791682776793965654620679278911544074575359]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 336865457489401312066571278500520212716750988057643788094504406922104311802908047914366740327228232545262788846152491622058938748785754920877724812613810634800061760205646180370914394728030925605308877346257327438530908980841577234071835369085153718280560342607459387998711482605087673285538079037275422619191041658939139484763630163431133689886321327797482460926426885863574011747568721527404722834620496118022280977341263034773392313336424107818060461541251277822399823527866697836001170600502156925665768517756691835153330347364673913731795722045511758773852208577828321408633968924000413767506999079670005050392867086726300199164351828906369587573448743239435678663978196262685012900728915490146684584582737134243280076023099927021259279792685436233944458226969852469763639760403757790651779293776002033722346473135373329511536363932672016008716007270441392983188702398721358027491255982281467323768623586072184218362476211780133931905507188158213714915741363313430311002068858973872699681022153789756150396958802054079715002520292199514462270962680099861644998239429163104665571894915072957927317407032266549236990330547601145761323488950326191152904201874638729950028887421714869485307849252034385958214950678682403956228693442015758038157405805211946843134714466214358867347506198100873372517140456829138191574157995974865869798575394440748909357353218929785332378518314972579528640779557888613321672723892634500224068928842660383891318837388803827049220037737184984580468869905217781198446791585946997804753115676588735954840129331543354097945740299998190237877253008616466924641501402816464158430547385864256922575757690036926701886668785721487021516731550801764156557216641896040309163942981896969952579487690774667836006860920435431006637183291546918556549525934811724949251742384070293239171685681801118673442828565760227545029635570427702590182754785897394232559641381630795219508702720994543443341177908352290109217073388294911071515080388865556864541315982177491959319993607708641491270956184091986918143277302113525689481517863984113064010300634833721138629543408961908812404935804320859737645736620398943391803930818813170582936545705636488820217683273234686602535451867950756282052890017303921990414518758009909084655348424592144075630897042090048244761818314429862993524660433203253881301964624010945710219724759961854843526086943490136988217090719907944135524597920196785593358093729117194461438189291651943702701960706499748077818383026273763778276608877199706371527316044954025099442417116841711832591623709410226971999187477612539682529919726672867370344326301802397098809593805926846521974729493277973007939613198687933046960926160321157965712806879927776766972306735319251396531370339040555891846608109975222504213810716751192791439876021518922571679709755847977816229835019848487315851516262831225528918454944288082509800532626611829914519586889404122969236475458394336902874973369528040523015642896005192479956808164211627841866735041680631355022067985268294603631097738467610128183659065869494381490931324446349695466568093922085178307746180704841770084985579178885571262018224696202629811253309691792752922893958164470950924926000912202900549910835036202435786648676764400142891242790450361001833133993224815235595202436765283093017401073163527602323983301430206290460936374437502695869582389672472981382708808411178850338311481691780316017574015595627808044524984155447120526314684987931477673355361091583107125749391188790197854046717686028213259537029568959656443620443265666526054053193444824764964277574788538860081954560704480795835669398119247619675498219592796941191702323778243777707938820007675779346475511345410832917874453)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1904750941136268359102756485268231243469799888068205686074941606707694360735915520,304671740017608549830270470,28383418766168952731223321074845984762987449585849145819132209562781621772,1604554069186609381551642025485,1904750941136268367335301517253856373667124856105300003669968192986323785211584014,232514868293735083725363885936822389291218332491856579458762222644260110212626,36749301304219057397267,307089591692866605198646805,275657519914511885409754646,301050276284162521898294807,297422908529473087269969432,31436548934595548847642,30992789678531565876379096182627867,127827189869121828132732866611557615747655888597793209547953418533428351602794839979990562,256314706512447442462744099,6228816243121226863909629223116287410403103902066188361258,270825949499359412725259819,252571494337902819915676777259990654509,92816594765805310556955144067758663352653658463795,51628917244805870110677911242749162059934042192061654759251512,127827493351836211168424182001765893151524929616613798872105803180849827342727430863199803,4107749086650342973,3464721778320697866857407193762880201124557299003555234924764943228478,37487135018548069375552,28383337859994450389269326398438343232389243675766155328640546724218019398,33650104057087244508743,210375525024782773476138568,15603905021462829570334603811810567061181730148851120495040989900142755367082695466582,33945143970446965907031,307094609675629017053273689,24015472387221949565587707439226458,51628917244805870155420973727174496239083153119210373674573404,31436548886215157980767,252573441568105699873661650736127024737,232515420487362720304768160306625401627293789927848641934767780608405234654818,22716853391916786698027702912458339,696981373615767788967370575634326090686054,20122368936631224314107737525558887,257528356446190115055902312,297423793973223808626892393,1350403942564537838235371818403174439132779,2416724952245188803117626334828,2436554964677522463775326412397,301053965632928879660015216,37635303532075701673590,31436512846421143690871,37339507038180726316666,31436620998791220076155,259946208121448173377920636,3464721782740194408182172182314991273389460759626235809426062193860221,301054999191141112865398398,3464762924171193846565635356758558733355818682930724411883744874339967,28383337879747938171012315563455093824296795027965499922439943291094834816,1257880076069948437562737532545,28383108700452198909156092195283652754711222259013516577078889444570701442,28383000834333038089135593926039145924324086307591773736113645305763602051,28383418766171966524705996591869955442475711727041617130583052971418721924,10385802025136883935279261779664517,28383337874811424498982847288467862673872064584674693348840646888909577862,20203696703488673520364641367891591,84416120105873029470470410794578517640,85080896432375420562882314982115384969,257528356446190115056688778,1904772656349720503202566074317039002458322639334621628127897230682063088334544523,3464762924773967288592890030984817489654711815360170996788856028536461,28383337859998668822359769136629531467118337817589365081942683087836946063,85075865770806650350441064556095118994,2466237717670549623838492696212,81853548186593037870064481060550849173017295068821,3763488853160777663870545043095,2545513032424336043826134097560,10884026937243897532069148304969246812118621851,307093723817714255209832092,20852783340498275064686309718924958,36602447800010035338911,301058835699517911549025952,2476177510334555939558418128545,270821816563995774673002146,28383418780978493747102201370656902292680392491904708319395092417120968356,264781763735840319162916519,32321956572955123752618,28383337860000075408072983794364315718929149744674352131484377050390601388,19554233678300153738653375117041325,232514647329971055716446368540548550046634963583969838257304291785004309946031,3109852884902137712962876284592,15603905024176927450300977726641898385593990721648287715474756603546511610218176978615,1709766039860482061696417324677295856557753,1285060426521840917223159052494453521686207,232515972465249893048124055936162356314492594680264505029072915490014854258370,1047153874327204320515192732016996825227943837912826980873119932195914805348399278582779485894,422942282264227726296242969633729986338021246892458464696431681223,1904776276950855777829878981457254674769439972293526159970779041590173752577892053,20852783346543937684947298684772054,232516303978308140200728595855201777799292687182982806524761426134457171975902,1904773561196340970804077277824634611148398609806956803909244486821714754534252255,301058983813968420764688096,276871759909884330202275553,307104351340303661748002530,15603905025986178952493582431986970302580787194240806141651554494405445754475816820451,20447016290455841378974566117940965,295005647204103772118818534,15603905024176264882650040327960983439700678474026434264554369721087041826743215070956,295005056854223827994549998,2367221859996695764190116355826,276875449258699078823485171,1904766323859439373976116604840346787540697878916868152667125553415027822464737014,259947093583189105867464439,24339961226686310358480019850043130,210375525024800367004917519,232515310072892911038023884600393902373744760278024400717378586522907468242779,199392962369014254456686341409119444861,166173459780896683451999504693614681982,1904773561748413226018482382496276780558600041193276219762409021826195106619596739,11062411053626450785305882912840675993832431564,703362427772177459598346200577122826534398228356354390748646678126628389662083086744713815431696416382968,1904772657122716059485705635847956400184319937521521019445502463563820044798271487]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 14058192448387389317311137060311792902739232142922457655912474818112495264420678754545641609114161554707224648040882387809555665321326847731744643052153032669733737851406327579778408591920572962220417390611221704670561102204642835428780496306552412919327267048034656148081116317969036030444834396625247503475044523391067266770065952721494284601780072063332947386390771467337506375265843465305171819888292470049043320744341585773353390650636386247952937035445999721584871902641659032341868051351437962087499105631101334840881336334205001513484127313452272059612409809318080583311426748021056649847406242966933282735820189162539809828417488665526605146859005112578244132103210943621093292200792835146061928046856452386257908067253637834279164993313835973645954578428861641140244795134796516095444341254022720971233762944281864246028756797214801139710098225127165997731782450767932523325224867871825677702011178024666862997705074097527700060801840567784950048204093325325303415810186046000305259222915775195931032781486741990887494525296574277606029683155051414926535715107221925566685063137653662256595889182082978111416077938998880661715822899728630257794813312624881478837661146700535690133673996180424145157059452314125684610997309062705056789759593674036276039624744062826996640834314547725546231462752301476984575882494079106139530166558262856565683881422065245590589763942806340557721659620248470812112217434220603231883571152200483020749299617139267204369883610497696998883890987155281366265845575288940317026828296177994939570996676604266396560806836506724525982711699755358214517509286341318917584664626930184884003251085883771028272767855052422221975018451929556247803849094194776612424414012808908248919695801056857863976132419563077541450499673969073443562485200687799114199456880213618141177503391225654090712841487175112971690299440152619414547697425387959219327222401167937042018977124722536535010488436071311836588959172628230208963045409033275386519652665505204414325071186121061489797803107953317843550056488688944529071733690232734559943634980706971143187459026752590535993722049546342721442088749589907942251738895855699951622703061993394177894073138843550541766877325528886212353618630460088603586412436579006624293805058693064491219415075790062801281962568547411679843552097874544324633864433101812647712787377615062105164663370841702993373360107453668818066324021473297751437594896358175929693254458761968173059011630844956778673779102499665865351221303344888273617910983130510473153584628520158696437843081720203942105889079371824975965449318206688118129218344474059007219641797191790916919783489990294271372282443165578290188850929392620994423643748854725276737891278616974591756037465697723422847500058405309481327132149399589830724778079353821968954143971992056143436698622025482050068587198981331469069221041844838219738152066523626365846926641175408850270732955866109766895276166286986335869145854175809935048461630948585854825634981293928034522839981753973120590037077777782377945778514492318202836454155219569423975423443810916945828701610785401957335172701024073452116900824667320115369246378045317629362714812919369612658745461239258464076918694517835423724342928795809535867194712397638248408313380)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [18580479933617009446426314949304333,299847400960540079474614386,30911660040108546434440618560201013,295005499630151179220853047,295005499630151179220656442,8578349731100095478273504166669318739813416909788405124629792820952449943988138703087341088416059,2416686261896018120989047169362,422942282264149896582702786956758249942001851591522336469962072425,11329998273769373810855547798796188739758891376,127827189972884206395658958903808501555922722702441940003487159310647960307943135268184435,229721881895267356502237556,15416493386689754300513593473180023,24339485793635942417332289520443768,301049538378357577257623929,38633489330495262208948370457917107522279833930771565158138966216166620700924058667374145657995276060993212260733,86238945395240202746461570125643038035841040654745,15603927238162675513789415903159880034212056237206519850726196776910080673929820512671,3464721778320697914746796719632009837769533739619392814734568120525264,1904778083441201018817999214569087430787635450357808590497207968142114155725201877,170823972399068558044349051641807020502,28383270460127782512651879702565650772599577227416667022430842804740432373,682505193825203330547955779324818479227596891615437305,21238934941808870097230799118429737165389290749831863212976428248647095947940588385153050485545034917410044773042086086582783]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 29298123634020804149634305273977959166766721032197065895630965123908409511462857400756071942871834039168999473610762873994380684156685114263444461810071792436581278473832242159732277114387644872191882547837573656433185454287221921260864323762507006037457847513362463903902450815034118460704527177533509702511422124678956322250231614394528407682526940540041772340610850034092696510362454461621229488719960499987248195122173219298624592965450716553962507148168528872292477669304886729060367987333403822782893107700578727569952421382482818883989253738556334544815989980454052938953213639437900645194435344339963584344590442872328141529327559107084386711050113632567266333237707585910578481883818162228788176211170799950009184010650082285210004752914171003565940526864879055973733123092240745462519513333423372015981016912323836412702316665299052308037799188293178097273463665888471666539030009175632266399276061732912639607539487334375661980235721323959377999389841831725484250008721172246948701149145334205098915290859352535230865834585555409785529974571530042763158758890860505109865507775168189512269866636919412892624072056450477638976313492714987645567388114637569818301596469127123675307197231662246439702391306338412460788459739555624812044557661690045914974930258158853294835971853669914504233872668428789236488399446088108649410873149734378086238457035460885167362443485139607580655692533619568968741911345228032775047573340955556280302140051562836849765138764255316704840257814161487365394031264127789699727263559272182561728405286531901829247789456893597347416370702632036261939605144920073806481765715413073637457142971328442743640382526602001413651713754534164795434126168260674836432602891226916096566442835902024423294504208935193383172708157112046135960069057909736457047788625082847952873298370588750633219418222275567469096255581448430119113982343637937040573373236078390979900529607444999181535236874343214580312735610202865237634189717734326666540712137653359665424794916064880043802686514053795170276079878419819870056985622952025817434232533022364250811742587442112266466325550504951868716169630576006900451073849097916302965735279558910761994121540455456416875441205555439814976247016534950185037623891208578451019555136680327715007625742019345670642991380749168240038865425091085189674827630197873839555319578642402456600529437861439110043249271925242128651603559628301455992891991371546597026001140381166187280356416056211734554903028657310272405754663435227316175823220458416895264833906553978851354258221472126003653505757295418161063942322471970723178591420286522342865801424946049288388628634696772361962695006045612433458693770741101008383510392977440755588197098698656247676220830338737889421798110862082905403329753169461042206558186981094339827776814324487088082922323468343541869085298918787235788479042656658502155507454450569831255019794917331470766610087692)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1904750941136173956497865365782101141605764868981990520510494489398212800037397051,28558900523671824005089457423032893,2525695110135119783458046681662,301050276302181319259103809,2386991415660262021921964728903,165507384894864844945265952432606913187,2545513033014703918377827082916,290164629966060217620013735,224882634860178119077438120,1143500081296681268200734430683144867527111684697957035,24339961177118580614634365438304943,22432411854889262752435,3464721778320697857876113766327859656956308681227319038091138737644221,37634672962157171811007,232516855888782281035060779494412255971497965545612141111151109668376757019367,6302292200999905342353752615515573230017844190418905735920,15603845729580318405100888036167780328787408571578654705776020535054330685968633176819,270830672514492581113635573,252573441607618231214372233678394139382,31288920815652421903095,28383418776045395774894558071156332638302830875698851798126789076437574392,696981372398872730349841765408486441132794,5709671416650001182430174320750046927195120379,25475964284228668315058909844972284,304675871025422751275328253,301058836564314606005330686,2416744297419774144186211934975,2139382854588404916955612619520,3464749760938326919651649848506203222329376533957816187371137572676354,302259497341767516307956483,11374741344233143026665970424520516869722546950,84416119897888222538150001747999335177,301049243176385011509764875,20852803126980523401078909984088846,297423793991242609478181647,232515420514314433020791448946555479001125567814370888131228713229163789427474,2436495720228595432262971630355,8578361951824165878937230302760064414504818762101599337870864298642997432743691694305862617015068,696981373615817341632513648589788972851997,2456354751309061566943063712546,736385646435851453441022134830014390995975022058185507,270826835195344703128052517,31731822944967077962535,379619974628471217819820840,8578361953813580315501743624572153169449664662218480946242732821703164087750179472958037139792717,1742394607262410518940951952488921359197049,3464772795389947734522299082245002037860704792018336409081702565946316,5709557067813683773750473736338643430239380431,127827554223298783296237816843756599062056032917375651324831945834305577944370669452927999]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 50535138452314063936300914707524801282214005772621090328263081017010949553696520289403087674733835593667270735091795336628598259395198975271913547966456584066234030231525440192523502907867412536131882622916470086761399846401915314641447292364282922993163179369106816882266817861689527845866643505237390646213235136273874082238167568438985918807819553905615647916817612995266154265830830051334523698816417531775668045879609898793859309981870688030541066136828716366130802098517676112922651037690239686729828267981391613749409086571794139710699443734886113192040949235061969462422403020134761216648303156615290203034243137405085620798132675946369355134584215372294957964293116195653976065077616544234051405961539223807316848030657712238720272407104635545660794424653570570843542303435254467916184894489064150698890871199198738879478887261555543615366982258253168557253767234829931729701834380053062613093138442654949382359495809493434575817475201692767089989655583687280592693377292562992380737815805875705550233954973139226681279660292861080189019760340971132608559544007814645760447187675486835185948675838948197733133356703103745963280481262960302283905840668118958277355387692257848512603062725491892046439555349799736214238144700469247401869121932252287823839776553653340760449956035205859583126395509805239979168749708942693414727042366336893769902413592000524488985678726436870886313705396267409445424438443694928488620936131188990480874628490311815951481252867579873233786918481080960726820595078636346477748232227636479700516864628354915427667136339798989254797091853789514680231589143556679086067851734236113739648685902941795438454523970612741382967770824834155662323960209197250470898999967692030781527728271382224204217638420917555506695270907471992895490600945070476860030195619255278725078592883993034467791065497272500339016492541343783002061452663735772205709776808413958496658625634238075249532036758283474085457148802740358626378276082077650435958834172150559659377109460075074217316363110782854999508020861470949348236000663662596998558735554448162640589060645726484279068986535882926125794078383697163710702191071647667178578953836228713209587133382700748395061019889348424107014330414528411830774149980029778063714409952043783532970624552868500938774277982312737415897663845774911617337537792306602406909540761847624654463422157717443626857939742150281033773403570060759228308369018305878417050587191609936379690167021857175678594549460221128701745577963470387172075982015103447919971937814519097169726591749076073987145924055186553245121375802317098021640817443546989549818775574629581152714816240453024305433234599172625281582898103549332766408814945760041431882954630213941022390511631321250329218928503970525814413217726198551501579154048420715995987622752848734617918463299694329319079006957148970783855353075016255459037115711723482820941901226269635278373846545516257001110089578056104345819321466263591159816505805869005072828913865219863154960754575333)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [28383418756295926024862122134788844905029768303834893684755061120292496418,28383418739834451939292370257637257856507821144488216569799927097618998310,422945897874749479311804087182793363496273894799476535893171250226,159522045593019667945372442063025906740,85080734143383199721626390246577939639,212686864563104973562392894458622158066,422945898291684050687097894364307440911922297319300496142411638243,1904778991159204138837485138856201381307586895472162396643534512646919959822083572,232516304045699779346333531761190290153894406694323227080198160346614860752376,422945897874749479311804087182791010736759871205707358012022072827,8578361952818569473681112110131332044271242533510173393268398160400227181215549828484648928159231]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 483745474221509173191051016837803253779350899245196836679414611831554992096066299368213948084316527775496989180180002277184332862638240383354878130193442136339331326267028803201490029690643577137088205440803408076032458172720290367316665066130853129049445239547326016399143727020082228074343597205470049065969171740544201514429967953167153899029893604634112905302057652349183927292796762709186069894780540969091400697708426492345315352412088002829822854810105965195046178616141040737506704655050933165925888871927555617454185988169215745327075969769539376623106544168336866927062467091960913619500377430058602128051103130504887713705881954812465021773667096158231787867270898087465353743389258985792552025824394196015333724165098137516129183991234158061083619375957859009524954032165918180043249069955171660426233124041048635502471481877709935785769828025704935414244530984637987284036316888359302758510695441307193144069456965904984989848300641303744385640059307380783954744766660375716345698433256131226824478389197652323732006474853618988010145624967713763984513892181298186379794318790487172597738292436316567148753694132491313563857029350921808794208936143031087086182073014385043635048933042311194369763436008076389841704149692145599144401016612305895149297321996348104511136404728479733524912969992180525853134729916673614530389387965977828917511897280140814205592117208758321118515550454071560244819798415712390330203258016076452132522371073898462943819198162943775395957604105385586196316882960104079582035543430412728906918363124859388932611903603035455184744996843542437370292701798156544914405252453394360426682033568356774024176158687305129254914303829750551898608937076062635458405679628446251268194953162608214140811360015681879163345241251271623857753033068419827529454583902761823908563869536215234399971602464039395427467209025743243645365808166644313603586763574548447257404625488249243108133541293159179299190382747172556109499642477927669076375917361986922520816955745168597245700820463063875022296364061967278342506746094921693108305237553309580422934387330717332625015003002637651523411137866376945533607121810171731319192327805621390318051667620782871880866734360259811748360678622036924237636699705435343423863613740603181139219157023747365186466407055877774704723458430738275327989173840890970637629886469751728238558461214467521285202042478884916472634960744498020900363465850653788672505664089010362455272581714135235950689387801800876372058130582232261784098301581708619425309172114804646302834279376006188154225491010642379639449980101697699930239004656708958182015252534342966655596314364410488433001739364917494694277553426684742989498030114175555178507060886784651600448964166179451505712448368701332218576204833379538747103029674015613676416207600705813338582973886031205309136007866220022399517840)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1742394607262410528612357950948604772886137,51629137924163754798804209861180503679067532816480329154832046,19554303001731214255016497054394031,3464772798805598438656235172195623260238516485134532498295109305902967,256315592190391944733566840,3464772798805598438664639029639521959543308568931964672702102507497388,32026880723170248697773,163512407106055497607063043837954631599,10973240797101630572086985925557503430237104048,3464772798805598438656235172195630570992493302171833469233940847798216,34535710009978527066098,28383418767815462409471878530626627418968059936821935511795299321834776575]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 882083013731908726481028897783469938901168468690039370311903622980409407582402482530135733690949431676900339532188093293426627173576322207813752604071706711163032704149852468475359908465955169277576423918205467076871943007590180916233226762170532493068369850246553235195276647602665965941322391335298221129828901460049349376948990817307308553241650662871493997274995883987624589799145882807093100389883537211607955280562657716649522292107334478335391877785022899847078981367377586468204909972380828669606900002213257854698584206954706809034862277784042662523524309946796345756834358177183723652995859837024159882239926414208871529544710364103087910375965703581711005507374413397096413407692854876356748863050702383436336345081610807649744723041856154164990560863158209528983480783335419725641585045830696418985444798545752318664593692223856895419877714661592902325022537620862192627878288090134176401869620361305929141561253591329380840662612427105713757386208600404157595665925848998460070574255575569133559844276330426747483943831169127863329952255586023310587783079340240370823396081358688442248266192067437527896356877450459801648036125503215879962594834283856278866839979772741146963967170311145190193143948157585842703647396155397668645322882811693329115116341649383947853692255573247267129001614155324348214540083399561247309281250104354684004744797665157479312930223537211003491245384882280102215607945486020293975283626370822882228169793828541937790725665700571918679482897952734465920255257198928646375887829304167121287217339098045628362268308091418627277534029979601900938072947559574906366151015232377481570936771320637131336070801199479131301104504597342572737506449800949902755399542496025029914609217375662577343817651452549452490749506840932501433349223092700280993398284485550727624497440538433339163874912519323278971583697044311014901214171467489208050576237942318114919101167931193649179242458617467660306554255347869436569205957074510737840197003702678097462016155066290238093947409548764854800858233580759622257899829391106946461929742478656711133142476707593901665175074865144547907528530884364828963751012288949398923590231527082340053094915881888983380508001042338071405749133314613951662318467106530122331402083664075045759208696773903500789578711243608729260647344292135691002693479792200248661742242543247090032721898267861882583234091928455545571541240693897559279967425552507976309319476042179536858551891248911872752229840767074329049946022887835165545702079102318842400719843735419941477164557176633536832451387282060463842168507090897011875185229629905889647400580759242684233349090107945956938919718399221119989449473383730671994553200364387290392553525215735071335417228205019133009464834680816165296226800225880711010370018574481620509375526461159838337122976758615895914587365529088002460609388164695196724888216)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [422945898291699028156278707543410879883867772692171142337089382414,2476177509301538271429877999632,51629137975059088218639875693998310872053129588086847721842707,299846662568260596524951573,680631867726080869210926761216704152119353,422945898291725966554457990745999210202704399220789440485721516092,422945898291684062014137029764802744600259549774979110673866172477,19797890041791246993900453969012798,305889668929454577869039679,188998433555428711556096897975516923865738633450984912693722504485631702225552511974910020,232513542619161859924178454380499721434803960681253896114120848776753901873222,3464757989264631602636632488291003436070400310766251938102343046670407,28383230028441733085685842017900038645455332537116955838718614920653318217,279289906697023172663289931,28383135660396857387255532920974509741656636924611912642874800227511838796,36749283285416058595412,227305653569562776970373205,70273740860558949719907208575781284318394004517740845190029508241131651648943759903684167030214109275,3109856503562993133414639052893,253901431413351854534928479,691536856232048340511687632346929394362464,19148892559436573398894741832771681,37339579100173347760227,257528208872182545231226981,28383405259861118265886776747975904241959217680188921087055399675107354727,1377625205448634740013510307810306161191017,85080734143383199721572292067951683692,232516966532456060774181446245138307172948671732768901386277255003066554263669,379621450331966111025309817,28383405301008374832532486742292390540542432469681428997617237898250037371,2525623776427347999349089085565,257528799168047884085930110,1290435816098342059618148597386228392044671,85080734083956028926662957472991422592,37634745028553745442945,212686865177167964631703080961911335112,769322778442371256279312195632438106214555560947460468,305894244748919932557601142,33650104151658129172859,275659882268902548737272188,34535439787401395218813,232513542619161859924055830788332754997232043128967567304122900214412342339966,166172485690399667443894345171471870335,166172891338591740477356867312026036608,659898955863514214128617799713647791180935452283133723901702580609,673062992322083862465857553174106595220797339208202362808491452802,232513542619161859924055830789794435040527192748147954254331172035080883415427,232513542619161859924055830789794970323752819126825477197871043069698315790724,34535601934582582520197,232513542619161859924178454380499632193700906098067979079467529740547255052678,160191284663678515975019053803954940295,653316937634229389959997922983418389230337614977255715117237152136,127826400674707558656639737795043557767082988026446357247638935686851841488650542494132617,232513542619161859924055830791622025841712250468345777963824063716801930733962,165507384894864844945265943636241459595,15416493386690197022331776322152844,10973240797101630572086985925539460442811181453,1355848463355920025909220346241205811980686,304684285785520993182591375,3169277630613869799247730158001,6302292200999905331440125506759597967578346490565000833503,37931099751079614065121,51628377710591224475157508151374626558865328331810598080621033,15603942074930059877398656747491930124019861438940116955137804491744269177315174263295]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 10920391054133374116371948659179065086752566740645915131448958149751094466205427875107692280920671097949118970681832225289805252513014657859815974694568865648567362605203743285466677486446914250568552479025992650401362868796033502558752158547617181380712977574831628004028473681673861341478534626623518405028989589571359954740855308072389185525766109310210054609083871783497713395951519755266442096407457443828495269389827638865045211393045478188478543665575275960196834140045529535818929033827587104917888226655446204152997474436621949184766436388786274344323929944696657998879065724193245358009790744835583282558178985953978285211940526341710302903067798936635062425911097131162574854177145614537625681540028439170002677058448827526425506288821005277793582873476583392725702518780106296797376784276899196230173228046627631306652383696985319781485775372222581271188676930134550492105269525448224486328135475001137161719517699302608587178570281564768548419377809489325597823540685983423558592597214683359061914409168208606809381306700630337464211244153146953638823678234639272096732194757235677508094015878906633569625332769864449666742091000254511329566939257083081985628615991846789670277624968372017379707699909171409500060580520718212993352561122408359565564283488772822301966103967119323904600546535425818216641035621045679408448491983986290092967849136571624310881242900470350738390825342532963381700371481584550976332963235033265255808949358816399066078274781980364727782239620710419798063833264702102444700971214683583736143215784702742023550049429312599183170447502681338740600675901818862371671909926624996783564172708694268836150487582795667618364274884701955684472862757353747947391235056242637640069520548137450754037420577793145313168026030921135134222045896294394796436034363936202749045160080343122912857816293078808609429666842154065381873016348680726899403925245383212212712005911402150372656485251160379305616942520003440064350126791674995865312641435681208730894224649916433054223152831799524200270393106468535845162784537231104766995016924589475573552587870907591045829897382487279681011121089084629109616616812909439284520150411321226600759487332665978868766085199285373574515207427373280894742994366798519181458541207116691761969346918289111465917396480865780355148238201945946463935229125084345537975607552518852371146012458403753659847155079290116338608880953422704688594394388554205774052931309801375089649030068131908165549540125679733680817689145301945855949446501425577660028786724107520722705914440669166639624746372810064316818192308743849479112347236238132495957257123360756350259264360340824060379988148896989698654275753055863554973792935899146051406481239255992180426707795866788684993341003672597611269119669683816182896425982620292360003052425860493428429726614651947020700292015430431727702956132237467946076307917237701459897737723412440521184068520133775037997244537899521861462069103222988568147003272086698233189901030072561859227136020882746777512122219543065028990838101439892630285574343358)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [299844891104318197011884554,275668146175924032565717516,20852832871399801743476239965891085,2466273990020272877568820816446,696969406425897053925368457537443566365248,19797454239743702809986264134232642,3109777922941762106782305299011,422945697007493946938019546433549501128864075946001972271122360944,28383000808003156729010721531778900752509800116188671720856997924874365553,28383000808003156729010721531957328494827984032952450868712561789970295410,659898955863514214128617799713650793314309127955208656570146499188,671417487764762656423702583991552571407360854401781126083078138485,651671433076908183917842953800864365347568024014178167722894830198,659898955863514214128617799713651117872481703342346067039637875319,646734919404944565791378046253192313832619816417277428132849003129,28383000808003156729010721531957328494827984032952450868820674570648431226,671417487764762656423702622108495633438780426889162901804853111420,28383000808003156729010721531957393838348732783755685769409328944539118205,28383000808003156729025690231994584008020130138917059264304505211388308094,232513542619161859924227494237807429774812293609261786567150883775735323830912,28383000808003156729010721532180423076380889890319654189094589296601344641,35421009621313155246723,2416734624242149630103517407877,20609216092972056582804497630210695,3464767858876275770904171814287377391961839167693815964636854648449675,34535439787402737396364,30830530399284500837718460707809939,252573928623278292400632431446867749565,51628377710592687136765736211186627043450255361473478793243337,422945697007493946938019546415604436328652240075336683803609148106,24339961217017412576773608484186828,3109834742898240070094595467986,310725223552958037332994774,2416735827854622320783062641368,232513542619161859924227509206507243957508045977864082763547375287198251100902,3464721782338263710746506106618482134431645708390785510698178327751444,301050276248127121098681110,2466273989577551046188070644503,295012731564574978445978393,3464721783744334514441092731522985853563338087871475243376047333190427,310731421695004399002725149,4576211425201859360,2436557382677474330521583987489,25962128096456822802563102191659812,1904773562521638029063649995778392297921512224131914086184917574315471543963888431,422944693088150856444391232436256937824337088970200393440950102864,17971592004029130079961521508015834940160257088139318153283830007579932498443736329044,232516304018754643224804857520733923764334429763677851608863115369152603106134,3783299521305050683868794792794,3464762925778131893817780673300205128723055745383605690625680758156254,28383337887976264426640475269680024596747636058870459440584729844203269089,3464762925778131815992452753121256546225556970815239561316042103729122,422944693088150856444391107209685994593921239782266720227595004901,297431321127621364546644967,19797889998264751588655474400472040,2436561008569273250905637596137,2436561008569273250905637694442,1355848464654370616631996584422839631522796,4715997632494738309273222404122028722801241407931246554010987839295358446132051585915102274330593094724889597,575675648168696347464733498437687363099561476499050382642311999208605941618146071998899163524895851031551]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 282158345566069959112999229232092178949478942394324907465721820645296184192937619899833783639239095394835348214716589917260809117496039807630990564815542374037450556662702866716311984241740273991278686022220929648013626639959777565127079663631821443335274048427923946259086596094775924227116724083037409928977267943227497071728766900954626828000716606657277407816298892811127497333962827998457101721582709419218479208255773244189552106267243932040755639541742290658001803868839663309136483057242571366800684467341035691154657173863435094715068552295747193927070289210853346902547709885357761392140008233956962862448261018512229001379590448087249388950073005961975275881122648304131708679279904389423275244289378424355047815840472520498348726917827537978944705312320245324894193383274671348794129459540241333353889259665701038952287124388072609577574270385419554094993433481105611658249194149850040978251765240990251884405091321317916311755528067723887017317800086174502506230914856108334554258490890145535353945286819536134904774853701552444311468865208740792810592440238301251771182515820617796495731727516918855883180613207016687273165099412050203097356666342048755181977761996861719477606351199183151527504466968942557874141157855060556044403722048223542592120153958301943419137619718439531678954246105262636918505304488222163114623463028023102469378995934523308510602160063457447212908358108777298669844680945064989987263989442302458642951418146172012434383397618028255630655904315229528737754492492549701051289563849009526102561501205649964215456656705943144900781083323170271972192140251325703855177910724619150272498043260891450662438102166436841682731334765956580347534934044970616351718112151140501034406655525412719468596401642796202761723661238209958332438099459405338587664280482360968398560636262046431629290672967914410047588190534403633251728426315387809350267470670015740700166371366162583957639420296780099355253525344071816440116027058760956887692700507667275676975024437663850097357251285139549664733419215249839398637770960429540328229805045903062471641567888448587486150126711750208153803664884318860029153633685142966814199348354652939117643507206809190363001469862832794780342135463080422995177483758863912522411140467954776332908495269488494647349742831134040051132565459820683395983339152363096533852346100363428535593091802090474175927799064955442218386052396489523804372146265122794714776748579419605422367445050247557380270348906977659536354974481320688659864443540326556984121684988282848995589332439718231271470725044468752025804988835843975952796326545225790649794104144909790180156225054655378551453714413707251663651183235269579653508819497768928789422249003719964988301659765749361893198877144122866307998362526993419737050996893689740534089504245308535694262967232906417334433508919032011265841070820009211018635820353920893236490316635363566730043604027370180058977368076888108257582849020767202350404513231971096336593660128902716768772854354489726048653246473662091033416280960384389053320128)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [422944693088150856444391205213667584149260011900231798899493186703,422940876193427025596837218319984937764031038280915256385362341008,422940876193427025596837218319983801949093233787371515339290324113,422940876193427025596837218323973433047769931966443635456254815378,422940876193427025596837218319985262282584696707642039541382917267,36749337333016076430486,36749301304219056385175,37487819466751489387672,36750202129710532734105,422943085904922288384754269989025363582062564310343659025964346522,302267762221753456221334683,276876482852898336198143132,301058836402119036642307229,308303683645916501410688158,280504588657459513487666335,276871169560024179972156576,299847400672267914899500193,28383337873164915335664764184994257038125360245936538014649480482841832610,28383418766168952731223321074845984761657815941872156912819923557475560611,3486192698523052831414101716132,20203538195173783657722684865162405,19960010633063415109118804873718950,168167139336991545411805400321502031015,165507384894864844945265943631678057640,85079273245348761317871070309357366441,212686864563103764636573279829447453866,1339506933239945138193621799231560516807851,156867727846904408840717657774124084397,301058836456188620181384366,2387036148129485328607315799221,1556484487813726344739214233552779939423759004869195301729079409860506501162383964181044800738,13381971624003563297959823989270695592199367937,232513542619161859924227494237806805343043740980444351834340562081894275886362,232515420325578351304992097868607851258259488220628796171847712021290207292701,34387865826016434924835,3853634456521475873375821588531097383374593689271640262479131261142444050957436307448828136344812724147648849722817162599,28383337859994450487372986256592029472698392617856936669467639598218620356,3464762922362603807279103216754971713016519873217459243021934141517275,28383337859994450389230413551389043099422755556194871245518151968279637502,28383337859994450511892921852579033974067905250565170296609334887407562239]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1570458770441689183375327253208266735626725069131004559945270588807350785234328223658823601742928379385889354331081655142611850980074465326422166451308827994053649299305684065827754741839668055267378328800404580839060096727911883908128023004407411659028227091662522527478827913450562749875905022556633985863900046254643729787483317771577851177568931307996043602382935306742780514310863224637016040042456193690278185184570303205976921548137653246719384946920353487390523110505650362014599268831498895397118385560210934073002668489462051627969411238067110047355490855510854302835931466445157544845599136715989076113058121196454970993965267597417771784351047519116918735268995733427119532205955191319272011984004989643417394200424966080782544031423888154279368156269412354196623961176974836903773793504772933170617794524674223600315064989559526434165315552050379360009347867819462860463300167977500856975192335150760263204140314712979104021690687219224064193066947206939554070122371542888574349232983417264551152799274152377225561294485550921597952607808873377326466654815141272636591844778921865118513042812828757654562154118109774578298976146156278781118637569352568657797379974615785007998992418494273280154948255298360629315640753772592380919886418457653746363385097811001937987832816105832950798418511549713819151412447887541955134136385252828475435346554778758713069965479439305975889384158561777096490438806189865564239447798811901006904635342269789741888685827358342024011845393742809872321058187726218178411820652890930623473351686641124487715364319967228538741114639576211590894582941266944485038754873960118791902483274074600501013181468968799227514325784703653270948558787639316914396646381106552653465953391507691142108917724427893674959172962474581274623684322370021358340942028303985107875609599304610329282109900870519030374801225859834376452327176559015810853709063261535749762255613575999506670367413190244692746499454295763064449761726598716540258310038074949998744627392507291437252417800677332466370868825359113710419733339281869167208563562571826740795076244205265797937630945003172736357512807337678275573929190890207198178947140520488591503644093109915929899029564470617877665436209790595058616122465554441366909825603615462998518964620592982419318000562818693204456229499346944583992379090257499978328290866527181718094419875565530135977570188262343566748906456882251784305087883040059324179570799489898852685756899612470079557926897333520740837410445912628789122561578411502842361992538668720494545915275855391559132605226522955460769325960331798062291692444642516140487327736090632499979244628204371046435806273722169337679637326334267611614353033627263438670192078054511487397042152268192148626971666975599102604528451721123781817873498599590820298867091869145718400970227867014269783141385395835699954460181547340442659095255270187351711091954917018337617594899711026174779619634994267494596578505289073372446505691479172817543789174860679496)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [3464772795389947749490268457765033895817785817900659020493425818349066,212686864563107391414068152513990536715,51628377710591224698366429899074397481829094860828223665483276,3783299521305122719464814521870,135287524023171754203315602009012147834653894850876506084211149066331809514131349152476700,232516414352308399938857646856697372520748027029684683094952151655865016790559,422939670720108760531242396684433147912470304461342865215990935072,299846663649124513536060962,51628377710591225545821977344724932607349073749827746978999844,280504588423245939216592422,51628524925955447460551418251951018943421491693620086872878633,422940675326105637593408521360813979460192641253037682210506681909,51628990873446097569692537505809152209762897855735417023639095,6302361055265801680875157768778843312629879070836690660922,28383000808003156729010721531243568519575877065898616661222561603140070982,422945496557211908652695517539212589843953300142563048777432575563,24339961197672090489566136931364428,2931576218994883743416842464853,24015472386006087626070777938882134,7284971432991886363769016458705319560594156988804673646355334255031007233238104128846834104108683572908961439,2198811231504868485608413638363,459426790461786418826850013,6302361055265444819935369706244021011936727542154608389854,301056327482821820817911519,51628623005671524557481645677323945380327705757130454603804384,310731275958511659052576487,20851822552729316025747651995381484,1904777181576337190734181134389905160200106670814691219004935040411044143797513973,28383068260531997315943863534492992606274614499101198479649239556967771914,24339654167988837840328397263384354,422944693088177806535966325839872249691370141504387949089575022393,422940876193385118498486847927706240966773777143579501025544777530,422941679662470113757141813430609506316347158547016674713982086971,84416120086082913803342902408424959805,15603808676111762531328092992559028047739622561822064444302377519636713412714805735231,51628377710591224564561962694601011041403177382291347711209280,25962128094038380723412692691300161,422943688334938625027141499304422081548223256686916391536413257540,3464769508398962867414108458667265831323697665776971662874241003302725,310731274589417372329455431,28383270468361733272171182846387504781905563617623901314855352787209695049,422944692818431650387718136746737674491347569968830984315734994797,6302292200999905331461393804056080108769601362414090858356,31436620992189586911093,28383418766168952731220326823321890694871343426257227163450668926083411830,28383230020207781786728111778199262851056667830332584757948169379774345082,28383000808003759968469089319960968664623026511148504475045895299012636543,276875449727126210991501185,295013469470373315278417801,15603845731389569866843693686959393758370866316165147846398409764832466926414970367890,232515751838598752456189297021342424326710610187117471532142552773763173068694,36749301304219056877463,15603912439394429759435767951485899488200899617885238604277470237470652191842713350047,2466271571725911845522662109089,3464762923367798405183324665545202388922614822833186142232375961989026,422944692892006404683719537213297905629980954210692320050681884580,149212574642645780183693325789065988099602104591142954790360425963640844979268080387043244,422945898536883346726337445545863709820176912567135750870927290285,28383391812805308930795700893950258071091168273249330912097781906603388846,232516303816527062210631241949573766484533536088257561497948660381994196021167,28383337859994450389287286426817897836816746335518655681279321101306834865,422944692818431650386781456430458263240506766300960008018196311986,307104350061043831988170675,51628377803389272498878388044290080497953749854712053227204532,15603845731389569866843692682525036383348118142935200542293500620891739216494914842563,422943086052041860309039288147728019190130505505479027969644965829,32470161148235592413127,302259497341767511475597256,422945094405805179529225189853438434287346817641095302578741063628,232516303964806774504954020597164614781714601914015235360866339254718016925645,85080734143383199721572292067683250126,297423793991242603572080591,28383000844207672591828354883791961995791686303272761922134296445091459024,6302292200999905451244111003850827496786276763934961577938,1699015829934823975451410728714517212454642999035620197592085206176550701677687572299590283220,232516303816527066429039770552540311449213270207384376876338872352059650093026,422942884865916493703966737983853172372876046434821651406066167803,422945898267164122033243672618607834639546783131687967230155173884,422942884865916493705037347981942839294097826220115587114239668222,2505880808719179108355153735679]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 7071001978084826931217309802176970955178263661851536337619939569780395439382395815314044974544506643934349459119842756735390499462793057343850840091338360052077359946420835601975352395779665058354751346651094708293808417949858320288372008060303766780046262716172909369624513380789851404308831088602238978283105711119335452406564621734516125876292114393097612122228375081434045267488879332476326012251335853470107966562264068976565891294034606261371330755185058312407090327043404928166598786302003405360861610371566360713766747570370279983899237869729206335484023602007903848728993045081824938074620628866788583419588724364355500173509616063076771332957640722585301989524057003292918445140398775721886205619563789911136171897716961392009201065288768981138806624599978256903581469977245468698124183705636677362261198228815884927219258418982013397352191505190040086720920674547809358025256111275963988343601073744007384926579111064449313178038459069265485802574988876459924659698987272536264110552228024060609317954972227250938833992527075937748321171502402214578136862859069973113417155416460123314362318327464104884168439049492154605641891046000488779541141039703501360795812235480069702407805490440108806140871207114493828916336720789077528772173782950095657937708550236781069600367265949727121459942628077298401734148511592602253292607199799703691912034246629214257976492996849612463671694339576605101647565639681832115635745079560413787488656927238825756063283220061791184150514408390985265735856496432964144867829545658786090981147290568337684793463302797257679218427153433980524105123867226804816986380663598262712104856946233861384046254243760243586779905984877872295777158706577680243431781712730538420158515096784207287057231339609974133904301166808705778707373423799324986890644304599913862526288419653695030338004167284909720273250861767218632896069905163097865087373277235694191323878646399636128934646003389879789410087759247717403156026592106308043248305658709869175411882664548516499361281977790001554687850182157007508531555218544851849821160675834134606570603214942238036313775758721469559920327912119589559863246596849146881976530306741682494501328882625927097950301177493835472950599027535346797210877078974572009449584836587880683282494103453472641122146986474798159731373466092394287732077092684864661168438613805706040557345836715634740142470164290029980320595399164852601906074903730685660819578427685753062488141311278507946018688526404926087418209427203247391197966247502729958778374435101041593985381971240221813033127046418801293243799397225871807001513571709824793524751179610681982684725876524251340806899546541442837940342176803374449736851873263525455122985094001315615403444392307839396049731510953848060595616975642072674761189927414032363049303569788626660528274924525071885055724075141793114408666771574931523147330162118776717693780641489504158872466469840720417873835982118774532331474287045958641104985922504557477796164668819112724591979627998564677315546870012981521812953164120802417096790624962222154848686168856960340706445386511259766930348148691656984193025167294421087395444364407262289386463326958652768)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [28383337868228401663701143500812264835062090696309582766320659625472307303,24015403015424706445376279420252288,232513542619161859924055830789794435029630845765923283152707463087022779773103,28383068260533403901675038586339634395490320621640960680627839100181688557,769328625876217290540747327679024408085553892215894286,1904773562521638037297601368352784663170805339161514222623866383135922132238610703,2466253429278463548403026080019,28383297420074449834976081046091948500096799072977558188276907218607943956,2416734624242149627904492613910,285340734747882974793609496,20852832719056109252045992474620185,3464771149885390413316256213608396378853087137954767644234061336949039,51628990804591831673441128389265006538992138594164451237048626,2476164203737996115334505771421,422945697694147733505709890678149408064196302697557525795938644382,3464730012271457398132076302441735068763691202743221531423063449416098,8029215701996652309718054416403402594352279972,25962128094038380723412692422668709,25680714168521618993575,3763492480381408793662777602473,51628623005672621085123057428063814691595171877065703660859818,310716369115802656746254763,422939670720108760532089852229883820638980646137332413102811918764,51628377710591224475331738042827408251040574360900631333188013,291384920799777601788948910,10385851615280202795499763614626224,11240795292974764084876422234882564359558312374,11240795257080253216622001382371385573181796793,6302385009644083379476242326634966455164729107837340234170,3464767859680529457689720020273115815869923175900662827980712643015136,3464762923367724749603967607504369405565565350681477872514939885597158,2198811231504868485607339897320,13918838806089865827610130850049203430946722181611849826124331684637468081086994533728405544645100,232516303749074537588477468090690205326100823127427029734906380992603948462590,6302385009644083379476242326634966455164729107837340234239]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 5583060176605638746702943484024084213723048353012899923715992875249758829069804033639994184780717223432340451595874791019531282146965088611925306533047885518124335212893287129246329160474756178066021885945548724653821625507352359167380590828565224082518588472047386238478787009390964006450018354586226049618515910011061794872033661737385369944521448486008442146877219351027971971060740914361784346855041317379374457965703234539259059666270388189275741152496545716731463146723819255286324956663023457846874714097551504250961394242232042685846595822457112951629843209153079455704189960786092674108578735772942095614288407100990050326099609893668854331524977467246303745497929356096878683358165484030649210815905995950997279850579684971664864224880556885672904697200521061224991870116129116796411152608409491629024051554454452764434121879931427216301739799678235955026389194943200299537876799838184551473163134456287078088030464440983631191227153089903174241801282117613602095411740922510568127611644376208168502633184741253784622992087085134236743724996079997345369660822186132575942812696018759884764741502522512687650170075680176034016702213961607569034728753684998107507639471033241602471172129998907963945888943201199158625077173367314581006898992581397993335373178240190019567567660587344833797284006865119308213345963517446577209975301578473846266629564383303187235656077832617022002796026845988157716206765944736239194695657814867261843280268827553717487810533126811865597104160799918459421848167223800468799974257451199351462743504201271286917628847048882629242395703105745730456714706811721700345228264012103533415724893293539577129619178696010836922211946668234992397208518735499498111596047670116592638040941869511912457836904802654594859091278073662757309911284718980996201484328393226709878850533310424916926195045266817759179106379799775428905031905950386362698790280116528422059862925763824617824377661552267556145908800139789809308708027886500972640438370466488239079236543540148741692577056900597326769415392908077138560657756870242422196949630829419130717361921287693595896991034333095848925208860165069785049331730911615097354255327556892115457769244748896543104779946692669998822464884511530333039667606699317521692650649487297137536087996883219863874345727688459571482648613624727113118287976891689487005825190521725166434958192513649748460205419716418929832856681260766570322746223576080340972068064909021725266576290257857349337229534553979558533267530400551596240311433533798891937179667185971510513137640301025855467962714492648663727157313609570354386096103788712255762861578269027794269226605304810452800400389075646872222821909240379752091035927718446479495716646019784455550927994647599960254030771573657857622479063839314311432419509754899808052724835187793655012360923036030520663674979324063892979794255914229483887839265512614001999488043645435400181865651975874223748289617040782889842583389642869113749243142990168851453)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [23193426248635744225073072814237772515770182086068321790224525748277084841811563655828,232513542619161859924055830789794568834102036949662132367017098977191815656153,51628377710591224519960454352961821661967456635599311451599578,28383000821169001802229394696983701668073889788079025072909014399322043101,51628377773450776432036425376517460749827458586577765659456222,6302337110023377064775319470823091731977792698545014190815,6302337114773926408456709873679313509853891963271974367968,3464744824223861260283457407727781573641018693362221096723302843298529,51628990831543750571623322193190766085877003557056441354171106,51628990831541922267279955893150544788400302483667138470884067,51629137969076798068931856007769557267225391126073753966883556,51629137969075336567294525104851353582392674843054098034340581,6302385011105585016807145244838651287881012127493272777446,51629088923229159677050032660513655870878355938969353353835239,51629088923230987401525013833325089855276545653381660496769768,6302379023333376872097889364341891649269480597137644204777,6302337110022618790433920909033786031211867762898347373290,51628377710591225367486794488474984121805282760203506698564331,422942282386845333612889331086311441835288756597550088053957997292,28383418782628418389481934908889817573896719265816527234707480478445613805,232515089176569893739428381471329345534933618717245670997936497469414053917423,6302385009644083379476242326634966455164729107837340234480,6302385009644083379476242326634966455164729107837340234481,6302379023333376872097889364341891649269480597137644204786,28383000822814506187884152994969967966359964973441853222947919835712860915,51628549460853531478273995970966126704491248501199731042431732,51629137939141223979617388964619475624542905687126523832578805,6302385000508270849459415379382599562500952041435635266295,51629137966079622158900591552949794461169434305424672464712440,3464769508399232682423426075411903177303330630543996274660130956391161,6302385009644083379476242326634966455164729107837340234491,28383189580287781232413906299853488923875284102525137852634972228712018684,51629088923229160256869407822309857550807031027826752509326077,3464721778320697914753008636830347623096833923335567699718600393634558,51628696580425455763292154673621734772432443636568674723050241,1904761801062277805877980037299060793929965262002628177458609742188278985335386882,51628990831541923248561754593930548649121742750314641318884099,28383337892911974678651757512396120808366087402624433702493779039102055172,28383270468362135791409771236080491127312586893481937310466568356428133125,252573766324358365350327731258912551688,232515972546182391204278989619665217662922682962972785003564379845464999998257,6302385000508270849448781555416320235517721584953392509747,422945295272982882189469428135016775623989122933257728266064507701,85080734004738746006905368801891889975,3464734949790250366926578625543825621909229758680822619536741291143998,297422760919493896913400683,6302292201000039277493372696894792414410903286976611234773,213351479175073726508293563716667061208,36750094003724708787161,310727584736199472156128218,10385851542738455350479259406709725,22717140643576434645281518821979103,232516303816527062210606716033512365876351671595270142068777798824367403971554,3109858921414632362676747088867,51628990804591831673348571582785153924264133831263553953084389,3464762922362603807286045349390718755651794241854566314032676694012903,159656362792551213501750746267816056731107699499790073236211380485185226507005655365071871]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 9232288690301438234529688987143136325945940548702076952859954757291834040566327911873451159577281227261404399529475279184723335720516579778524455351863216076419530594667755823960732290776103657855001815633027538741440047746235204226636570727438477086660182522909189733282104928616478233593230209876890557154863960732712948183815225934900188143137364440098623059035937649150993951952984831183393985493867969453372402369832914595696999885415453240288558128919335460196203922502522898926837630060279270902672696946887948451438658588097597882634299521826098757030705048545663483764404843322016441788325501134242118257471687667426564521858585426385773303227143976879344322921742259263234384268698943440319339487302239029630713930176390108170744223914194218268676181337623015148487509345111510263488604618318859738455794419111466861368511518491411279434278629393661282384627096781563864448674433119927793019786725943603897895239906171851672232059076632108874366171994235025935991162321075813819705960068193619105548626154771961382843131577378856642778516964612679400521667812692139945658937751041026155051048311718619250445144285845123990752770238685164808976816466638087361958668824443419309850936966661478619936422649914609390781324571339384855495056011517965581160725239755467865223006264521450273669707668893930045748384815039717152123795354560168255535186459141465658002125653203950950133429368589783847835139523837847501972496819746483962844626261926455801040591828554639673490888192428543831242748924530903244127236619087081292469245756573495302711122898892462254261270323448424436128727803605305527755439599928204585986205454601826194251278064328119568707638213248051016559331410140433119422219559414014594733581028982679441383006741453774009617943401850174318607545650882466093612805351190282824699895082888755530496141932759099750772344168160473460103891529731777183417859387454004592195670860577629091716611820791560989320429731587600158627265393348681179314212532846340510155332387482638193558571037503145315842546443187354916674203683267991583711656372259123626671500539205768560478050624403403198216875475507264303302883264244790191045205194746269367677007042703302021883820079368425711128690313832711274340393645663061579683445468781373535161054659508364714879541510878987183897721832829510419065975228047294945619375407006028622909256446614738866100237005616173701103841974094117821480858556943607327645294782290487475793639832670306872932056662836102214474296088924399752474341193310247444980703387929360193467763488105136960624646862359321499691972317860241386544694147614914817304891288521139957211831649764438545955228800625891971904815822969318134337009265205860595708627222890494410068704282456272123496081988165924250556068261198342537985994339585116059254654527612057029483298187262869640728268893395877615046613247052374586752511752868755377395918319723092224167571639805545585111324346338418475811145294198200499759741805752601873069232245458211848751964032083616501258331572309714017348900074931673391748725730631284689981)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [10714357124944712883307236915530870842657877569721517475220724015601410642379807559997202243662974,51628990804591831673473795493812059278818655686798444654900472,10385831779219303918521697246164217,51628990804591831673473795493812059278819983978481340354802985,422944692793911712598363595432944287515911978041682590201017152812,422944692793911720636801006714498582621310843727420385200693982673,3464771154907979161709183114351550841690204603229996059283113861068246,1904778086533655233907412062202738462081143169212261841117621840988601331303200224,3464762922363094232798252434531832318250034456705954716932771259758051,212686865177167964631703050171559425510,28383337896205996875686945183986418695856399590562156289721125262613951975,14273696600094356985304793659820453545999578602,467946025031940445900683700053396147562617484703113134770851753784933381775852841376186439761822457200600035330242047]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 280187213069426076309310031102352743705867068954531686213121906192389548620752762694068694384666178072633729744868807028169470140943011484618600622311821758266730109203545027741841436451695950966496276586190457825543993986721311231198067381912598772582541042659615987864615054205627921752744975581277055801631004374003582736697361189467589861278224270822505745451580622290867876091608594979728402500533268878285565319290768779281882417566619881484744394361540712450791333821057331898069139903611481125720912468859279581891351198552988452786876361150055382795961085817094719686337376138230151228101988135545598719249000860430591220684542823675110113185184120302381407964132783118863934245951910007607393329422195423861695561007391841029080219848960968007172773820530443822494064492158138030079691782896732040412715611587851007314550899273229917568144348729205995489468947149396033693157705529104040446972895789034278437360574473569464354472816808345949704877818042866373974910607008351333059442213805876370627313099834597104416551138836707916354712628707302160506070168321562097207121045230652612870573038234583378950775475969899931262439037462708813955648878705699189398083261749024941607445673361853873860431579306489902666157572046540447521820343727032418307031654900707959152485125606314419635357396063847603464332348210886391896526130780865193843088910368129770664447155650119134086824363068227423715265706579366823001575705834722852211800413600145379627023792329756518858137961350573615814707654834877278956895050891771796914390638508935532133532444490793575406960741539708626572321473809739706874532695780864147331504468467122890294993969307662433215844348375072058888029629470251630240054388015361408544017008844264751848122875329068508138586400869868911617310124179725968526300317114119255349382142393172130070845850760928237747468340687477238988759684498459898186302557236939518769995776716005314935114030014902811819494012943120489021561331913201229416034074794157841199903596736221980939797437682984655030371667170102535729737523334662285440063728305700144990026576714283967574500982738314300469536816556803402785258185020563076575563613396723888857617112291206132541535207101116755964999353612018283377010089659979341390150242163232024865393569789771352470047904828135008987035496303772731968780240756773717697318179455946968513199083769834965595277174438357058393151789777658224726815796646267200002890736535974195714061880080658256882291715873089628237354408272957726491636714116885651407899178667916702277653671111936177089676928991403270775734785374527630382319359842692733273079033880473481014006937541346278120594121874638732279497685913300414902049037824599431497377749502969100878403572586132091408434532248757731928754201373354603047271728995630868435256132315554665375592201846150811599032149)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [6302367041576151327328344176490729892433917930517388212007,6302382007352917595758273331255207063890060953084104685354,28383297420076056822078156642507496695779147706480100299337860117640918827,51629137945127534686124767317581768699348800935637223528609580,51629137924170697333027617647729580961821839646035892811741147,93181702647864752019771692273511528931489847097313,232516966397656333465034406497582203575865373407505414969013618612650629806079]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 39204356333325895728978675176109727989100017449378802737736780482689461174437727941041311262729809733285003000288357638480745127996777399162427104931468874000818353748564362387841836036089801352233522590236092054380644703317580118808110339234596784164924161892309650258172924403177259808290845844402837333316326132397991289776542944475304578731671247098605774477626761548715373836509273710051400766537493940510133736989925751725375128567767076646169492742114616460575842384898053431337223334981503591669071279689126270213933279031613962742867569745506664971851383804491628952588143112688628973232973161509433947727210401634473139331881971731873435478661377580269915380633389860764578895888124676683653441618358225248758755405000106734704796807393957435865506865889586206471787997140839531501139754052500492047053395091780584209260476557150097152688781749707404079640674505756084933150397089435664930112820139222927951419953648266111547343051847913446144975056329243579509363273986197683717448001687294561809099853069001416341533425525286496870094872881913653936169065841260454789324837922094566809096486560406254572399041034999764136370293895653177817549542199992318506619781099860831600394228121943081227327691897595915452012699804357523215791047160088269195832763101527768610107861657662434910390546785787371510581680746641072203088657220602169664031394603212309052951636419594079059947725506038531001557754730084792896992588149369563687627960909564862074990951626861978494953239112601456077688463645192418499184002945190663631084022059158189180556669559846800440740238435998721455165210876876599382626397793831227838563985131073533771898245967650541032105058795011259991251203941997501771441645437942199056888357747185694690919538126637465877573854264813522558870623394702217193351005372627655316166101946164986353771886348306838158510737647059263310982650411993366108147567846639989438575384883784799153979480196064570189543717635978469165328340077412758831842796805766125558408550527143556833308812650172991987280807379812883850105025886602653530428354860739724621697348873776623589989262776914112954329162870272071652565120631664084969394184446943033345152304211066794844145273316553866198536680158730963536375908416951304824949667307661472081356864983247032944039849934573248773726353468506145470242387550920642608478403539100776427255450153437986615643372809874885473077897069971605368867452241143169054803040800726493173039378914955668315295082246813387245268256938111201567731915050888101719671093153339481256122409756101094877972680870883906845215585835175308211667048817113548654398423944019308732484789070446979765535161631931157052990413107471280800023662848086417811231300634154704239903136997388527163780623194709581678161263525060307674903231099042803581044320015865527999689605375898208)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [164842445774226607383377899732192966759,6302292201000083878983770244998190956548342651726144092264,6302292200999905331440125506620946265326744670517949511787,696982703330798934585419044165379387537518,28383405301005964425528955249869681645075410076415203953780808405054535800,51628377710591224475331738042827725179407700162991097151109242,232514426541520739396155490890073419262731329031386792649123936000127265552508,6302292200999905456688628225548735595346816916531211810944,422945496140277328872473836160572492894694777012274203452622387335,28383391799641272472288916127038470266374775680214909977676824142133737611,33502422112677936674956,6302292201000083878985101988012766725228379028245583903146,51629064439218369482004175939460939824511020252427202000206251,6302376021042211088379920206702855428781449050806398368173,305889668875400382660917678,6302292200999905342353752615515573229279848317881374489035,6302292200999905342353752615515573229279884355477976267247,769322778442371256279312195669916725210102320306469361,139587412267661287622159964683000001593496740641266,45058064873627121102216983085537678663427273904408883564493703801989544435,104451702841931710252130024813829020645515727546878110163255777338232180945728188616458140575333235193,5431580398312658035842885020597695218983229325465628449311326084237203609200283949467261406094396097493613055]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 35093988448945038280716129463981922509547048286813594698271965024908926846821390024758978661535676454250317928700743252842914844152627790163924156941991904744106956159892413696206056731026790939977674448994366506014396165114897952792828395608737475012147119424845446453128821868295433437160189133017082837772255514659536583060702643373236613150981823368860565749675927142407053873478933151457735703813808489445540598820253046812637031546680301925347927545748174515089340396749225481718568415650397523632444557177951349428489552507236597061176585057715591512177642111196295945559014640533520581738922908750051541047125705457688338460669101360797458275538149177083674477268033355241424349490618207726907392423736454290613116593481057945550288234442159334553262191805373725505762734950870855820975601247849997125217903299595353383135065549140289267115902043022213868114199282084952768920573749740009304084447079691633338584119963470957793269228300032197132117147544415961524089217675703608934792673484451247347691319673370454510983620426956942046475279900280617292267723379498604207567390793249105591894328180213421218613419541143944040158237110072199717241069823452253253654734170665309717784853697820167968352348246850643693689638772023300356648124893710750792296252290144019972480368844276367350079197347037567099854255437148550168055510292306473172504115387563441923855994424774959025946644089535218315987029761132739122369291900406248539717894221388670005241894711139343086607117853545446564705976263213924931819357918846806503654975744899569651955822801767027209383656191161097486315101153809519773689401788674256716804463418318766865914067316760581838731356266683840777254504509155684547986332783538244565940760026676113584895568293424978304471416861891043171707335644659206151251981799631761887385520125646545081850179180562871436662359124813665571969691960305120211240193991476986659335085354565419619702808168877557713107704538951047723300859554749007487966115060157681864437881299211395737502922799756164835035618113115093768430906160341478485780399432909054355920669992283696659744406669000152142206262766766804245664550940956149933622538890023986589757414902358168659342519632806231245431854910524727217478056687141279532287558834547043712395676631149797102604345888986738714431812913702956994347749545028814370210976572857982865281474063959741156446695003338078736264479366581475410385775036702425427548254561526231316204699568647766761261000599230611590685493677850445406457752552200083955622893985833882989064737053839746919007280212527955802634219192784057679263480356873556811419531660937812324221945385841772031812366392106460633760753301796369169438617735303835586576570092823026298014695183934918163835396570830085970774257216130678999972739543247794313351145245920952837446482747685784093388015353195375004083448137874181644165)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [51628475886090100734817387089210936774932959790453392843619024,6302292200999905429466038547275819876936891598130920700729,51628377710591224965975354999854792450367698150683978704501627,6302292200999905331440125506620946266359888448234028153724,2931567750906138068823853677437,232516303749074537588452936189415027336154628896577843060233205703571521026942,6302367041576151327312390925522520049151939676334864612223,51628377803390368625106385554430846216682150164199594882120577,310731128745075759460105090,85080734143388031144791785526519053188,1904750943344854150026019584834145043757892951086785114614870355062298625830697861,6302364048420798073623213957518867175650995305548172114917,6302292200999905331444778454108768661981743362236176284646,51628377710591224475195625096059349830292043495950518707960807,6302292200999905331440125506937861333235441250151011597288,6302292200999905331440125506620932966109639166282263477225,422939670205163310900802560786919248514858851424676698858797808618,31585856004691940589144339642372859629411368752107871362758148350242569195,30923288355400046465550603079594232518868351102856534129337993649602542572,4745373553088717767172295457876241916753917488033729172826619275787245,42186938393362246566644127570502820225196234528062263138708988052575763438,769322778442371256279312195632439729654143636537752559,6302292200999905331440125506620941430213888131948300090363,6302292200999905331446107682104553577264351358937750977534,28383000808003156729031676542701026042852019162651898417277900644762401791]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 1073810688772779189705997125655689751065325754114406107134911494711568607023705008385044286998852005461063284624399324378347501224380632003444907034364306302180523653397147333930867649733181211187882066890735562556452861740889050613266001327775631103407462747771031970224822974803313992354197919516616061123068619341692000518381865560164965350224519864353483731515354107192554222440540666978325284690315154493550741044474781763641078239661349430239011413970930541720821149352475138345528308756416417516233573785308407727164875134289108699905273980705773649064523508759339068982083913625013462009833052516786193915720114759571221930449644232310777571325915012151470320510476796733516789883997381957032664261368519241747299738181695940019357765231972382813603316403483232793807819332607076434460936634299832991798058646481885609596394788354780569486128582967648577293342975327663158995189489329043715959934784858318688782813272079557331823161573148666246947873205967276229777983493238910572528065169119161996486435600008245276640066423816543988315833818918004374701054709343308384163010187306324133239738417803291685026857767513644312413992089845552995058910073125869153701911984651920834620643036418513750134440703765208581436705907511053141308285970556959296648084924013705696198174909139391118379136915370225316477256303469370123807970905528484315502330235018096408264787913532179080582301752532159391917445800438344176561490769550462534758680290356595333238888881159958915400790159548138023932362413480430773153831704627477829414490398088129573849439815032902015326713664463909894776026891327515640433929780937347890951049282148485422399811192258589357972722921081087753450089029980367656025547026630317036460395068973007939842765532343311109378248802954040350597895277294925395092535992654177867056006132821699282674770696236991368779702982957190251469641680908143911992355071698154510872279387762915901417159105474177569558578025761423811398883215609447785011749232181811950313601093467616444172367634734764840619276183735281292947741341705009432149028288714621828936887704860105322249417502332983997456084396274750342558785755331244904093807052871725154438939399842317844484882212804481878210764120957310241058001284595016679091583372296240134929928455438889281190086705604981808690840666570525006919145363434132016554133462935836501460061084740158752422727609541084203088306224819824648482166376322087793266079887169910553219011147132631597101304568675968924091602983401098781556276999114227587202936031966513823019878949710226615756981867695844286033957963936117465388453026004566444182789044783682734791938216739406201017076864037494686209784399006071201766184241194640326164686780884262026204525113023694375317757042301128062257488552959528284914240304593348087714248059402050118791735280971839984298228595759484767691015511306792567846118978917911960)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [93911471977828522495033227005912854762518989389089]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 290 s22 15360 (Replay.Compact.unpack 290 15360 3538536779211799502504763468094554570903148589629228047539457270320018491589412959251664659678090090353077534300853187030323194340279279935727269052715837180251592095127435560865429828075337954475450963588576639220206810529482937875497652218256074834210199552434112976432002499750578583191932337946630242317265174003073279802529550558186710659227519033201359641970341768369239333833677973504537165583391739888321539629711016300423947246763928777396709611840029218165612455523911993143334394600764901138819865326962315635513933593920926093756029633236438858777846508458337830528016810355475401551865164583652694287275522268196368560532122201969917892751998555581089159227869349968956252185751393462067957190531037092232696860681675915530821801797527733717773430573944966481325179033605332473532883751991782117239043927772545474437272966323208373452420114338019281986051252041769996860690619111659895680660554325484394863842754186737425892686163787375451880328952098624777121126216362778008958859768431084113062950052093803450698729490135981978588520752445572437166154141939641240974286977550513295503763951234099857836990793945901887161403994504218953977511293646519883321926496043770793036075466971660387301895528442085437895358536363489419505025941050884337610164741233908607075890039545120184206706420813934602779041967224705315462497744866702666102845778818902581388323538194561884070273344701694148088757064910168691502610600539672668479901546504935385419760135154137735406486378808269070209007282697777561884626297900060741330564641451325420829254386658298149079044)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337520581971511939126372929953489411245445854011598515684245504 := by
  have h := step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))) 15649
  rw [show get s23 15649 = 231584178501592337520581971511939126372929953489411245445854011598515684245504 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have bit10 : assign z 22 = true := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 60 = false := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178501592337520581971511939126372929953489411245445854011598515684245504 : Nat).testBit i → i=28 ∨ i=41 ∨ i=45 ∨ i=52 ∨ i=65 ∨ i=112 ∨ i=120 ∨ i=157 ∨ i=183 ∨ i=192 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337520581971511939126372929953489411245445854011598515684245504 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337520581971511939126372929953489411245445854011598515684245504 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337520581971511939126372929953489411245445854011598515684245504 : Nat).testBit i.val → i.val=28 ∨ i.val=41 ∨ i.val=45 ∨ i.val=52 ∨ i.val=65 ∨ i.val=112 ∨ i.val=120 ∨ i.val=157 ∨ i.val=183 ∨ i.val=192 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
