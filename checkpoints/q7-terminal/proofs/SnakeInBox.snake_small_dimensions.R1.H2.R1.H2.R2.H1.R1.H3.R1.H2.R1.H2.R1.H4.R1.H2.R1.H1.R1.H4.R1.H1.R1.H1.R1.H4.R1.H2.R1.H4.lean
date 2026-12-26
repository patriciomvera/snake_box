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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275109379))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (.fork (leaf 58638879653990817760051331) (leaf 1089541)))))) (.fork (.fork (.fork (.fork (leaf 7147429601283) (leaf 37933755179011)) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (.fork (leaf 108311090339971) (leaf 90719172731011)) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))))) (.fork (.fork (.fork (leaf 108312969388163) (leaf 7231862348606289805445)) (.fork (leaf 1105927) (leaf 39033266823171))) (.fork (.fork (leaf 39033669476355) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 109410601984131) (leaf 109411004637315)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (leaf 22541666164741))) (.fork (.fork (leaf 22541666230281) (leaf 40134926082057)) (.fork (leaf 79791760533807327459983364) (.fork (leaf 84122371432581) (leaf 110510650499205))))) (.fork (.fork (.fork (leaf 110511187370117) (leaf 92919001391241)) (.fork (leaf 110511187435657) (leaf 110512261177481))) (.fork (.fork (leaf 110512261243017) (leaf 6198790635083801870468)) (.fork (leaf 7379454313395251101828) (.fork (leaf 7379454317793297612932) (leaf 1138699)))))) (.fork (.fork (.fork (.fork (leaf 41232558546947) (leaf 41232692764675)) (.fork (leaf 41233498071043) (leaf 41234571812867))) (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (.fork (leaf 111611906973827) (leaf 1155085))))) (.fork (.fork (.fork (leaf 42334217674757) (leaf 81000833945388945089052676)) (.fork (leaf 86321394720901) (leaf 112710479126669))) (.fork (.fork (leaf 112710479093893) (leaf 112711552966797)) (.fork (leaf 7527046280383705464964) (.fork (leaf 1171471) (leaf 25840603766799)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 81605370723245044522893318) (leaf 96217938927759)) (.fork (leaf 7600770206283894702214) (leaf 7600842271574514024582))) (.fork (.fork (leaf 82209907429036952849072140) (leaf 114908697059469)) (.fork (leaf 97316511015049) (.fork (leaf 114908697059465) (leaf 114909770817679))))) (.fork (.fork (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)) (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316))) (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 1204243) (.fork (leaf 12645793161219) (leaf 14844816416771)))))) (.fork (.fork (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 83023128322179) (leaf 85222151577731))) (.fork (.fork (leaf 116008477155459) (leaf 85222285795459)) (.fork (leaf 116008611373187) (.fork (leaf 98416693764227) (leaf 116008879808643))))) (.fork (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 46730922074131) (leaf 46730922074117))) (.fork (.fork (leaf 86321931657363) (leaf 99516071190675)) (.fork (leaf 117108257235091) (.fork (leaf 99516339626131) (leaf 117108525670547)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 117110136283283) (leaf 86321931657349)) (.fork (leaf 99516339658901) (leaf 117108525703317))) (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 99516339626117) (leaf 117108525670533))))) (.fork (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 1237015) (leaf 84023517546408279781031942))) (.fork (.fork (leaf 87421443301523) (leaf 100615582834835)) (.fork (leaf 118207768879251) (.fork (leaf 100615985504407) (leaf 118209782161559)))))) (.fork (.fork (.fork (.fork (leaf 100615985488019) (leaf 118209782145171)) (.fork (leaf 118209782210711) (leaf 7895918115861830975622))) (.fork (.fork (leaf 1253401) (leaf 31338296188949)) (.fork (leaf 48932092911641) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772))))) (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 101715094462613) (leaf 119307280507029))) (.fork (.fork (leaf 101715631349911) (leaf 119307817394327)) (.fork (leaf 101715094462601) (.fork (leaf 119307280507017) (leaf 119309428007063)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 101715094446217) (leaf 119309428072601)) (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488))) (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161560200) (.fork (leaf 1269787) (leaf 32437673615379))))) (.fork (.fork (.fork (leaf 50031738740763) (leaf 85232590831888008332066826)) (.fork (leaf 87421711769747) (leaf 102815008792731))) (.fork (.fork (leaf 120407194837147) (leaf 102814874558611)) (.fork (leaf 120407060603027) (.fork (leaf 120409073885339) (leaf 102815008776339)))))) (.fork (.fork (.fork (.fork (leaf 120407194820755) (leaf 120409073901723)) (.fork (leaf 120409073868947) (leaf 8043618172539877081226))) (.fork (.fork (leaf 103914654638235) (leaf 121506840682651)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381))))) (.fork (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 103914654638221) (leaf 121508719763613))) (.fork (.fork (leaf 6936696433977169445004) (leaf 8117288054694580748428)) (.fork (leaf 8117414157133615939732) (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8117414157133615890572) (leaf 1302559)) (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582))) (.fork (.fork (leaf 122606352326807) (leaf 122606218076311)) (.fork (leaf 122606218076303) (.fork (leaf 122606218043535) (leaf 7010483411371519295630))))) (.fork (.fork (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))) (.fork (.fork (leaf 8191210140077751713934) (leaf 1318945)) (.fork (leaf 35736342749209) (.fork (leaf 53328528793625) (leaf 35736342749201)))))) (.fork (.fork (.fork (.fork (leaf 53328528793617) (leaf 53330676293663)) (.fork (leaf 35736342700049) (leaf 53330676293657))) (.fork (.fork (leaf 53330676293649) (leaf 88521357631641)) (.fork (leaf 88521357631633) (.fork (leaf 88521357598865) (leaf 88521223381137))))) (.fork (.fork (.fork (leaf 8265006124671624741008) (leaf 23642117529603)) (.fork (leaf 87650737709102135901454371) (leaf 91820295217283))) (.fork (.fork (leaf 94019318472835) (leaf 124805644050563)) (.fork (leaf 94019452690563) (.fork (leaf 124805778268291) (leaf 98417767637123)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (leaf 24741763391523))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 99517145063587) (.fork (leaf 125905424130211) (leaf 99517413499043))))) (.fork (.fork (.fork (leaf 125906229436579) (leaf 99517413531813)) (.fork (leaf 125905692598437) (leaf 99517145063557))) (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125905692565637)))))) (.fork (.fork (.fork (.fork (leaf 125906229436549) (leaf 6641602578041397330052)) (.fork (leaf 8412526040113757855906) (leaf 8412490009117514285188))) (.fork (.fork (leaf 8412526040113757855876) (leaf 1368103)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 96218610196643) (leaf 100616656707747))))) (.fork (.fork (.fork (leaf 100617059377319) (leaf 127005338443943)) (.fork (leaf 127005875314855) (leaf 100617059360931))) (.fork (.fork (leaf 127005875298467) (leaf 127005875364007)) (.fork (leaf 8486285992611741450374) (.fork (leaf 1384489) (leaf 57727112241161)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280))) (.fork (.fork (leaf 89464347826477860678565896) (leaf 97318121824421)) (.fork (leaf 101716168335525) (.fork (leaf 92919941079177) (leaf 128104447402149))))) (.fork (.fork (.fork (leaf 101716705222823) (leaf 8560118009301034123428)) (.fork (leaf 8560081976655523119240) (leaf 8560118009301034123400))) (.fork (.fork (leaf 8560118009301034107016) (leaf 1400875)) (.fork (leaf 32438747504683) (.fork (leaf 32438613270563) (leaf 58827831877675)))))) (.fork (.fork (.fork (.fork (leaf 58827831894059) (leaf 96218878664867)) (.fork (leaf 102816082665643) (leaf 129204361732267))) (.fork (.fork (leaf 129205167038635) (leaf 102816082649251)) (.fork (leaf 129204361715875) (.fork (leaf 129205167055019) (leaf 129205167022243))))) (.fork (.fork (.fork (leaf 6862972516324592599178) (leaf 8633859947400709554314)) (.fork (leaf 8633913991695816810634) (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042)))) (.fork (.fork (leaf 1417261) (leaf 59926672416811)) (.fork (leaf 24741897609229) (.fork (leaf 59926403964965) (leaf 33538393350181)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 59926672416805) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))) (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 97318390292645) (.fork (leaf 103915460059301) (leaf 95119232770189))))) (.fork (.fork (.fork (leaf 130303739125925) (leaf 97318390243469)) (.fork (leaf 8707709976289488486564) (leaf 8707709974640019669132))) (.fork (.fork (leaf 8707709976289488437388) (leaf 1433647)) (.fork (leaf 61026049810471) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 97318524510375) (leaf 131403519221931))) (.fork (.fork (leaf 105015240155303) (leaf 96218744414351)) (.fork (leaf 131403384971431) (.fork (leaf 105015105904783) (leaf 131404458746027))))) (.fork (.fork (.fork (leaf 131403384971407) (leaf 105015105872015)) (.fork (leaf 131404458746023) (leaf 7010555477762724118670))) (.fork (.fork (leaf 8781505959783715651750) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (.fork (leaf 8781505959233624260750) (leaf 1450033)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 35737416622121) (leaf 35737416605737))) (.fork (.fork (leaf 26941055115281) (leaf 35737416605713)) (.fork (leaf 35737416572945) (.fork (leaf 132503030849709) (leaf 97318524493969))))) (.fork (.fork (.fork (leaf 132503030849705) (leaf 132503030849681)) (.fork (leaf 132503030833297) (leaf 1466419))) (.fork (.fork (leaf 63225878437923) (leaf 63225878437907)) (.fork (leaf 133602945179827) (.fork (leaf 133603213615283) (leaf 133602810945699)))))) (.fork (.fork (.fork (.fork (leaf 133602810945683) (leaf 133603213631667)) (.fork (leaf 133602945163427) (leaf 133602945163411))) (.fork (.fork (leaf 133603213598883) (leaf 133603213598867)) (.fork (leaf 101716973740181) (.fork (leaf 103916265447589) (leaf 103916265447573))))) (.fork (.fork (.fork (leaf 101716973625493) (leaf 134702859460773)) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972))) (.fork (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)) (.fork (leaf 9002857884217955877012) (.fork (leaf 9002857885867424645268) (leaf 1499191)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 135802505339063) (leaf 7010591510958326464662)) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142))) (.fork (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)) (.fork (leaf 9076653868811560468630) (.fork (leaf 1515577) (leaf 35737953443865))))) (.fork (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 66524279021593) (leaf 101717107974313))) (.fork (.fork (leaf 101717107974297) (leaf 136901614297269)) (.fork (leaf 101717107875993) (.fork (leaf 136901614297257) (leaf 136901614297241)))))) (.fork (.fork (.fork (.fork (leaf 101716973658265) (leaf 136901614280857)) (.fork (leaf 9150449853405299277976) (leaf 1531963))) (.fork (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770)) (.fork (leaf 94905178124558541550665754) (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562))))) (.fork (.fork (.fork (leaf 94905178124557991190806554) (leaf 103916399583387)) (.fork (leaf 105015911211163) (leaf 102816351084699))) (.fork (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)) (.fork (leaf 9224227824150620029082) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9224227823600260169882) (leaf 1548349)) (.fork (leaf 35738222026797) (leaf 68723839311931))) (.fork (.fork (leaf 68723570860077) (leaf 68723839311917)) (.fork (leaf 103916399665309) (.fork (leaf 139100906021045) (leaf 103916399599773))))) (.fork (.fork (.fork (leaf 139100906021021) (leaf 103915996946589)) (.fork (leaf 139100905971885) (leaf 139100905971869))) (.fork (.fork (leaf 139100905906333) (leaf 1564735)) (.fork (leaf 35738356244527) (.fork (leaf 35738356244511) (leaf 69823350956091)))))) (.fork (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (.fork (leaf 34638576082975) (leaf 69823216705583)) (.fork (leaf 69823216705567) (.fork (leaf 69823216607263) (leaf 105015911309487))))) (.fork (.fork (.fork (leaf 105015911309471) (leaf 140200551866551)) (.fork (leaf 105015911243935) (leaf 140200551866543))) (.fork (.fork (leaf 140200551866527) (leaf 105015642808479)) (.fork (leaf 140200551833775) (.fork (leaf 140200551833759) (leaf 140200551768223)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9371810785588751483038) (leaf 35738356260897)) (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712))) (.fork (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)) (.fork (leaf 96718788228421268019740704) (.fork (leaf 96718788228420168508112928) (leaf 1613893))))) (.fork (.fork (.fork (leaf 55531042086981) (leaf 97926681079912863791333380)) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 117111747289221)))))) (.fork (.fork (.fork (.fork (leaf 125907840311429) (leaf 125908377182341)) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268))) (.fork (.fork (leaf 8412670170696942895236) (leaf 70)) (.fork (leaf 198) (.fork (leaf 6912811079) (leaf 4899528711))))) (.fork (.fork (.fork (leaf 6912925767) (leaf 5839052807)) (.fork (leaf 6912794631) (leaf 807167736395659413314345648134))) (.fork (.fork (leaf 13893181639) (leaf 14430052551)) (.fork (leaf 15503794375) (.fork (leaf 13490512007) (leaf 14430101703)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15503843527) (leaf 15503909063)) (.fork (leaf 14430036103) (leaf 15503777927))) (.fork (.fork (leaf 69521130762156212991049862) (leaf 1646665)) (.fork (leaf 57729796874311) (.fork (leaf 57730333745223) (leaf 48933166964745))))) (.fork (.fork (.fork (leaf 57729259986953) (leaf 114912455614661)) (.fork (leaf 119310502125765) (leaf 128106595147973))) (.fork (.fork (leaf 110514274869385) (leaf 119311039013063)) (.fork (leaf 128107132035271) (.fork (leaf 114912455614601) (leaf 128107668906183)))))) (.fork (.fork (.fork (.fork (leaf 119310502125705) (leaf 128106595147913)) (.fork (leaf 8560262142083443753096) (leaf 74))) (.fork (.fork (leaf 202) (leaf 817072465783336024931681452042)) (.fork (leaf 13893214411) (.fork (leaf 14698520779) (leaf 15772262603))))) (.fork (.fork (.fork (leaf 13758980235) (leaf 14698537163)) (.fork (leaf 15772278987) (leaf 15772377291))) (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (.fork (leaf 1679437) (leaf 44535388921925)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 51132727140427) (leaf 59928820162635)) (.fork (leaf 51132458688581) (leaf 59929625469003))) (.fork (.fork (leaf 51132458688525) (leaf 114912724082885)) (.fork (leaf 121510062301387) (.fork (leaf 130306155323595) (leaf 114912724082829))))) (.fork (.fork (.fork (leaf 121509793849541) (leaf 130305886871749)) (.fork (leaf 112713566560397) (leaf 130306960629963))) (.fork (.fork (leaf 121509793849485) (leaf 130305886871693)) (.fork (leaf 8707854109071898083468) (.fork (leaf 1695823) (leaf 44535523139655)))))) (.fork (.fork (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (leaf 114912858300615))) (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 113813078204559) (.fork (leaf 1712209) (leaf 132505178579145))))) (.fork (.fork (.fork (leaf 132505178579089) (leaf 132505178546321)) (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360))) (.fork (.fork (leaf 1728595) (leaf 63228026200147)) (.fork (leaf 133605092925651) (.fork (leaf 133605361361107) (leaf 133604958691475)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133605361377491) (leaf 133605092909203)) (.fork (leaf 133605361344659) (leaf 8043744303020015894674))) (.fork (.fork (leaf 1744981) (leaf 102762974726248130400632900)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 119311307530389))))) (.fork (.fork (.fork (leaf 121510330785989) (leaf 121510599237829)) (.fork (leaf 119311307415701) (leaf 121510330671253))) (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)))))) (.fork (.fork (.fork (.fork (leaf 9003002018649834291348) (leaf 1761367)) (.fork (leaf 52232775721031) (leaf 65426915254343))) (.fork (.fork (leaf 119311441748167) (leaf 122610110881991)) (.fork (leaf 135804250415303) (.fork (leaf 119311441649815) (leaf 122609976631495))))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 122609976533143)) (.fork (leaf 135804116066455) (.fork (leaf 9076798002144061571222) (leaf 1777753)))) (.fork (.fork (leaf 66526426882133) (leaf 66526963769431)) (.fork (leaf 66526426882073) (.fork (leaf 66526963769429) (leaf 53332287332377)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66526426865737) (leaf 66526426865689)) (.fork (leaf 66526963769417) (leaf 53332287234073))) (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136903762043033))))) (.fork (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (leaf 136903761928345))) (.fork (.fork (leaf 8265118743802991411352) (leaf 9150593986187843240088)) (.fork (leaf 9150593986187843141784) (.fork (leaf 9150593986187708924056) (leaf 1794139)))))) (.fork (.fork (.fork (.fork (leaf 52233044189259) (leaf 51133398212635)) (.fork (leaf 52232909840411) (leaf 104576584825608357357961242))) (.fork (.fork (leaf 122610379350219) (leaf 121510733439179)) (.fork (leaf 121510733373595) (.fork (leaf 122610245066955) (leaf 138003676356811))))) (.fork (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 138003407790235) (leaf 9224371956933029675162))) (.fork (.fork (leaf 1810525) (leaf 68725987057755)) (.fork (leaf 68725718605909) (.fork (leaf 53332555767885) (leaf 68725987057749)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68725987057741) (leaf 68725718556749)) (.fork (leaf 105180088500219139439820828) (leaf 139103053766869))) (.fork (.fork (leaf 121510733455517) (leaf 139103053766813)) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661))))) (.fork (.fork (.fork (leaf 139103053652125) (leaf 9298167940976811344076)) (.fork (leaf 1826911) (leaf 69825498701915))) (.fork (.fork (leaf 69825498701911) (leaf 69825498701855)) (.fork (leaf 69825364451359) (.fork (leaf 69825364418591) (leaf 105784551419033653416149022)))))) (.fork (.fork (.fork (.fork (leaf 140202699612375) (leaf 140202699612319)) (.fork (leaf 140202699579551) (leaf 9371954918371161194702))) (.fork (.fork (leaf 8265145767599913156766) (leaf 9371954918371161129118)) (.fork (leaf 9371954918370892693662) (.fork (leaf 53332690051161) (leaf 53332690051153))))) (.fork (.fork (.fork (leaf 53332690051105) (leaf 53332690018337)) (.fork (leaf 53332555800609) (leaf 106390194929471084095537184))) (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (.fork (leaf 1859683) (leaf 133606166798563)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 133606435250403) (leaf 133606166782115))) (.fork (.fork (leaf 133606435217571) (leaf 8634112179769926238370)) (.fork (leaf 1876069) (.fork (leaf 107598678076773038304280612) (leaf 107598678076771388835266596))))) (.fork (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 125909316706469) (leaf 128108474179749))) (.fork (.fork (leaf 134706081079493) (leaf 134706081079461)) (.fork (leaf 130307497435301) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)))))) (.fork (.fork (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))) (.fork (.fork (leaf 1892455) (leaf 61029942616135)) (.fork (leaf 57731273252903) (.fork (leaf 65428391780423) (leaf 61029808136231))))) (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608413863)) (.fork (leaf 131407143526599) (leaf 135805726941383))) (.fork (.fork (leaf 131407143297191) (leaf 135805189808295)) (.fork (leaf 9076870068535266394278) (.fork (leaf 1908841) (leaf 66527500755045)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66527500754985) (leaf 66527500738601)) (.fork (leaf 66527500509225) (leaf 132506789404901))) (.fork (.fork (leaf 136904835916005) (leaf 136905372803303)) (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 136905372803301))))) (.fork (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899593) (leaf 136905372803273))) (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (.fork (leaf 9150666052579048063144) (leaf 8855486620552901755048)))))) (.fork (.fork (.fork (.fork (leaf 9150634525732254580904) (leaf 9150666052579047833768)) (.fork (leaf 9150666052578913616040) (leaf 61030211084363))) (.fork (.fork (leaf 59930564976683) (leaf 61030076604459)) (.fork (leaf 131407546245323) (.fork (leaf 130307900334283) (leaf 130307900137643))))) (.fork (.fork (.fork (leaf 131407411962059) (leaf 131407411765419)) (.fork (leaf 129207851638955) (leaf 138004481532075))) (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 59930565189677) (.fork (leaf 68726792478765) (leaf 68726792429613)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 132507057873125) (leaf 139104396091627))) (.fork (.fork (leaf 132507057873069) (leaf 139104127639781)) (.fork (leaf 139104127639725) (.fork (leaf 139104396091621) (leaf 132507057823949))))) (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091597)) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (.fork (leaf 139104127590605) (leaf 139104127590573)) (.fork (leaf 139104127393965) (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084)))))) (.fork (.fork (.fork (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476)) (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292))) (.fork (.fork (leaf 1957999) (leaf 69826438324271)) (.fork (leaf 69826438291503) (.fork (leaf 110621361578709332567834702) (leaf 110620845065368920025317422))))) (.fork (.fork (.fork (leaf 132507192090855) (leaf 140203907735787)) (.fork (leaf 132507192090799) (leaf 140203907735783))) (.fork (.fork (leaf 132507192058031) (leaf 140203907735727)) (.fork (leaf 140203773485231) (.fork (leaf 140203773452463) (leaf 9372026984762366017742)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8855513644349823500462) (leaf 141303419363565)) (.fork (leaf 141303419363561) (leaf 141303419363537))) (.fork (.fork (leaf 141303419363505) (leaf 141303419347177)) (.fork (leaf 141303419347153) (.fork (leaf 141303419347121) (leaf 141303419314385))))) (.fork (.fork (.fork (leaf 141303419314353) (leaf 141303419117745)) (.fork (leaf 8892402629997261095088) (leaf 114))) (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (.fork (leaf 7852679219) (leaf 8255365235)))))) (.fork (.fork (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 7986896947) (leaf 8255332451))) (.fork (.fork (leaf 8255332403) (leaf 7718330451)) (.fork (leaf 7718330419) (.fork (leaf 16577896691) (leaf 16846332147))))) (.fork (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (leaf 16846348531))) (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (.fork (leaf 16846315747) (leaf 16846315731)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))) (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (.fork (leaf 68727329415269) (leaf 68727329415253))))) (.fork (.fork (.fork (leaf 64329148571733) (leaf 136905641320677)) (.fork (leaf 136905641320661) (leaf 136905641320629))) (.fork (.fork (leaf 139104664576229) (leaf 139104664576213)) (.fork (leaf 139104664576181) (.fork (leaf 134706483732693) (leaf 134706483732661)))))) (.fork (.fork (.fork (.fork (leaf 134706483601589) (leaf 9298276040562678857908)) (.fork (leaf 2023543) (leaf 69827109511283))) (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 69826975260775) (.fork (leaf 69826975260759) (leaf 69826975260727))))) (.fork (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 136905775538359) (leaf 140204310421735))) (.fork (.fork (leaf 140204310421719) (leaf 140204310421687)) (.fork (leaf 135805995376823) (.fork (leaf 135805995245751) (leaf 2039929)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))) (.fork (.fork (leaf 113643749955257345633878072) (leaf 141303956300009)) (.fork (leaf 141303956299993) (.fork (leaf 141303956299961) (leaf 141303956185305))))) (.fork (.fork (.fork (leaf 141303956185273) (leaf 136904835801273)) (.fork (leaf 9187586568371679461560) (leaf 2056315))) (.fork (.fork (leaf 69827377979507) (leaf 68727732068459)) (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 69827243696235)))))) (.fork (.fork (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 67627683504187) (leaf 67627683373115))) (.fork (.fork (leaf 140204713140467) (leaf 139105067229419)) (.fork (leaf 139105067229403) (.fork (leaf 139105067229371) (leaf 140204578857195))))) (.fork (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 138005018665147) (.fork (leaf 138005018534075) (leaf 2072701)))) (.fork (.fork (leaf 70926889492573) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304224768221)) (.fork (leaf 141304224768189) (leaf 141304224719085))) (.fork (.fork (leaf 141304224719069) (leaf 141304224653533)) (.fork (leaf 141304224653501) (.fork (leaf 141304224522429) (leaf 9335178535360133824700))))) (.fork (.fork (.fork (leaf 2089087) (leaf 115457138711704186634747998)) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894))) (.fork (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)) (.fork (leaf 141304358985967) (.fork (leaf 141304358953199) (leaf 141304358887647)))))) (.fork (.fork (.fork (.fork (leaf 141304358887615) (leaf 9408965512754617893054)) (.fork (leaf 2105473) (leaf 70927023841401))) (.fork (.fork (leaf 70927023841345) (leaf 70927023808609)) (.fork (leaf 70927023808577) (.fork (leaf 70927023611969) (leaf 70926889590881))))) (.fork (.fork (.fork (leaf 70926889590849) (leaf 70926889394241)) (.fork (leaf 70926620958785) (leaf 141304359002361))) (.fork (.fork (leaf 141304359002353) (leaf 141304358969585)) (.fork (leaf 141304224751857) (.fork (leaf 9482770506747171569856) (leaf 9482770506746634698944)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9482770504547611443392) (leaf 9482761497348356702400)) (.fork (leaf 3187075) (leaf 3195139))) (.fork (.fork (leaf 3219847) (leaf 3227907)) (.fork (leaf 3252619) (.fork (leaf 3260675) (leaf 3285391))))) (.fork (.fork (.fork (leaf 3326211) (leaf 3350935)) (.fork (leaf 3416479) (leaf 3449251))) (.fork (.fork (leaf 3482023) (leaf 3514795)) (.fork (leaf 3547567) (.fork (leaf 3383707) (leaf 3211529)))))) (.fork (.fork (.fork (.fork (leaf 3178765) (leaf 3211535)) (.fork (leaf 3457297) (leaf 3277079))) (.fork (.fork (leaf 3424537) (leaf 3490073)) (.fork (leaf 3195163) (.fork (leaf 3277083) (leaf 3326235))))) (.fork (.fork (.fork (leaf 3359007) (leaf 3457315)) (.fork (leaf 3211559) (leaf 3309863))) (.fork (.fork (leaf 3408169) (leaf 3424553)) (.fork (leaf 3457321) (.fork (leaf 3506473) (leaf 3375405)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3391789) (leaf 3457325)) (.fork (leaf 3522861) (leaf 3359023))) (.fork (.fork (leaf 3457327) (leaf 3359035)) (.fork (leaf 3391803) (.fork (leaf 3440955) (leaf 3522875))))) (.fork (.fork (.fork (leaf 3350935) (leaf 3375425)) (.fork (leaf 3408193) (leaf 3440961))) (.fork (.fork (leaf 3473729) (leaf 3506497)) (.fork (leaf 3522881) (.fork (leaf 3547567) (leaf 3195205)))))) (.fork (.fork (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3260743) (leaf 3293511))) (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (.fork (leaf 3260747) (leaf 3342667))))) (.fork (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3539285) (leaf 3359067))) (.fork (.fork (leaf 3178845) (leaf 3244381)) (.fork (leaf 3211615) (.fork (leaf 3244383) (leaf 3277151)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3318163) (leaf 3408225)) (.fork (leaf 3440993) (leaf 3490145))) (.fork (.fork (leaf 3514795) (leaf 3539297)) (.fork (leaf 3391845) (.fork (leaf 3424613) (leaf 3457381))))) (.fork (.fork (.fork (leaf 3539301) (leaf 3211631)) (.fork (leaf 3244399) (leaf 3285391))) (.fork (.fork (leaf 3482023) (leaf 3252619)) (.fork (leaf 3375481) (.fork (leaf 3408249) (leaf 3424633)))))) (.fork (.fork (.fork (.fork (leaf 3449251) (leaf 3473785)) (.fork (leaf 3506553) (leaf 3539321))) (.fork (.fork (leaf 3187075) (leaf 3219847)) (.fork (leaf 3375485) (.fork (leaf 3391869) (leaf 3416479))))) (.fork (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3539325) (.fork (leaf 3359103) (leaf 3383707)))) (.fork (.fork (leaf 3408255) (leaf 3441023)) (.fork (leaf 3539327) (.fork (leaf 67) (leaf 195)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 90119) (leaf 1138695)) (.fork (leaf 1105931) (leaf 1138823))) (.fork (.fork (leaf 9664782352) (leaf 10200743943)) (.fork (leaf 10201653272) (.fork (leaf 10603446279) (leaf 10604306462))))) (.fork (.fork (.fork (leaf 11677319175) (leaf 11678048302)) (.fork (leaf 12080021511) (leaf 12080701492))) (.fork (.fork (leaf 12482723847) (leaf 12483354682)) (.fork (leaf 1695751) (.fork (leaf 1105999) (leaf 1695879)))))) (.fork (.fork (.fork (.fork (leaf 14227767303) (leaf 14228185172)) (.fork (leaf 15033171975) (leaf 15033491552))) (.fork (.fork (leaf 15301640199) (leaf 15301927012)) (.fork (leaf 16107044871) (.fork (leaf 16107233392) (leaf 16912449543))))) (.fork (.fork (.fork (leaf 16912539772) (leaf 17046683655)) (.fork (leaf 17046757502) (leaf 9663807499))) (.fork (.fork (leaf 9664815120) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 10603446283) (leaf 10604339230)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (leaf 12080734260))) (.fork (.fork (leaf 12482723851) (leaf 12483387450)) (.fork (leaf 647179) (.fork (leaf 1695755) (leaf 1138767))))) (.fork (.fork (.fork (leaf 1695883) (leaf 14227767307)) (.fork (leaf 14228217940) (leaf 15033171979))) (.fork (.fork (leaf 15033524320) (leaf 15301640203)) (.fork (leaf 15301959780) (.fork (leaf 16107044875) (leaf 16107266160)))))) (.fork (.fork (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 17046683659) (leaf 17046790270))) (.fork (.fork (leaf 83572547584016) (leaf 86871082516496)) (.fork (leaf 98965710602256) (.fork (leaf 102264245534736) (leaf 13892714512))))) (.fork (.fork (.fork (leaf 123154966773776) (leaf 125353990062096)) (.fork (leaf 131951059927056) (leaf 138548129792016))) (.fork (.fork (leaf 139647641436176) (leaf 86871619387416)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 102264782405656)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 10201194520) (leaf 13892780056)) (.fork (leaf 116558433779736) (leaf 123155503644696))) (.fork (.fork (leaf 125354526933016) (leaf 131951596797976)) (.fork (leaf 138548666662936) (.fork (leaf 139648178307096) (leaf 95668115193886))))) (.fork (.fork (.fork (leaf 98966650126366) (leaf 102265185058846)) (.fork (leaf 10603847710) (leaf 13892829214))) (.fork (.fork (leaf 116558836432926) (leaf 123155906297886)) (.fork (leaf 125354929586206) (.fork (leaf 131951999451166) (leaf 138549069316126)))))) (.fork (.fork (.fork (.fork (leaf 139648580960286) (leaf 98967723868206)) (.fork (leaf 102266258800686) (leaf 11677589550))) (.fork (.fork (leaf 13892960302) (leaf 116559910174766)) (.fork (leaf 123156980039726) (.fork (leaf 125356003328046) (leaf 131953073193006))))) (.fork (.fork (.fork (leaf 138550143057966) (leaf 139649654702126)) (.fork (leaf 102266661453876) (leaf 12080242740))) (.fork (.fork (leaf 13893009460) (leaf 116560312827956)) (.fork (leaf 123157382692916) (.fork (leaf 125356405981236) (leaf 131953475846196)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 138550545711156) (leaf 139650057355316)) (.fork (leaf 12482895930) (leaf 13893058618))) (.fork (.fork (leaf 116560715481146) (leaf 123157785346106)) (.fork (leaf 125356808634426) (.fork (leaf 131953878499386) (leaf 138550948364346))))) (.fork (.fork (.fork (leaf 139650460008506) (leaf 14227767375)) (.fork (leaf 14228774996) (leaf 15033172047))) (.fork (.fork (leaf 15034081376) (leaf 15301640271)) (.fork (leaf 15302516836) (.fork (leaf 16107044943) (leaf 16107823216)))))) (.fork (.fork (.fork (.fork (leaf 16912449615) (leaf 16913129596)) (.fork (leaf 17046683727) (leaf 17047347326))) (.fork (.fork (leaf 123159530176596) (leaf 125358553464916)) (.fork (leaf 131955623329876) (.fork (leaf 138552693194836) (leaf 139652204838996))))) (.fork (.fork (.fork (leaf 125359358771296) (leaf 131956428636256)) (.fork (leaf 138553498501216) (.fork (leaf 139653010145376) (leaf 131956697071716)))) (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 138554572243056) (.fork (leaf 139654083887216) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 33] (by decide)),⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩,⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 18, 34] (by decide)),⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩,⟨(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)),⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.sepC 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [1, 21, 37] (by decide)),(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 13] (by decide)),(m.upC 5 1 [7, 13, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [1, 13, 37] (by decide)),(m.upC 5 1 [13, 21, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)),⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.upC 7 1 [6, 5, 39] (by decide))⟩,⟨(m.upC 7 1 [6, 3, 23] (by decide)),⟨(m.upC 7 1 [6, 3, 39] (by decide)),(m.upC 7 1 [6, 15, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.sepC 8 (by decide)),⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.upC 8 0 [12, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [10, 0, 40] (by decide)),⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [11, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 41] (by decide)),⟨(m.upC 9 1 [8, 13, 25] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 25, 41] (by decide)),⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [13, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 42] (by decide)),⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩,⟨⟨(m.sepC 11 (by decide)),(m.upC 11 0 [9, 15, 27] (by decide))⟩,⟨(m.upC 11 0 [15, 27, 43] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 27] (by decide)),(m.upC 11 1 [10, 9, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 15, 27] (by decide)),(m.upC 11 1 [10, 15, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 3, 27] (by decide)),⟨(m.upC 11 1 [10, 3, 43] (by decide)),(m.upC 11 1 [10, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 11 1 [9, 3, 27] (by decide)),(m.upC 11 1 [15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),⟨(m.sepC 12 (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [13, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [13, 8, 44] (by decide)),⟨(m.upC 12 1 [13, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [12, 15, 29] (by decide)),(m.upC 13 1 [12, 15, 45] (by decide))⟩,⟨(m.upC 13 1 [12, 9, 29] (by decide)),⟨(m.upC 13 1 [12, 9, 45] (by decide)),(m.upC 13 1 [12, 5, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 13 1 [12, 5, 45] (by decide)),(m.upC 13 1 [12, 29, 45] (by decide))⟩,⟨(m.upC 13 1 [15, 5, 29] (by decide)),(m.upC 13 1 [15, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [15, 10, 46] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 6, 46] (by decide)),⟨(m.upC 14 1 [10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩,⟨(m.upC 15 0 [14, 11, 31] (by decide)),⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [14, 7, 47] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 13, 11] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 7] (by decide)),⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [13, 11, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 15 1 [14, 11, 7, 31, 47] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [18, 20, 0] (by decide)),⟨(m.upC 16 1 [18, 0, 48] (by decide)),(m.upC 16 1 [20, 24, 0] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 21] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 21, 1] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 25] (by decide)),⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 1] (by decide)),⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩,⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),⟨(m.sepC 19 (by decide)),(m.upC 19 0 [18, 3, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.upC 19 1 [18, 17, 23] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 27] (by decide)),⟨(m.upC 19 1 [18, 17, 3] (by decide)),(m.upC 19 1 [18, 17, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [18, 23, 27] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [21, 22, 28] (by decide)),⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 52] (by decide)),⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)),⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩,⟨⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 23, 53] (by decide))⟩,⟨(m.upC 21 0 [20, 17, 5] (by decide)),⟨(m.upC 21 0 [20, 17, 53] (by decide)),(m.upC 21 0 [23, 17, 29] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 21 0 [23, 17, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 17] (by decide)),⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [20, 17, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [23, 17, 5] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.upC 22 0 [20, 18, 54] (by decide)),⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 18, 30] (by decide)),(m.upC 22 1 [20, 18, 6] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 54] (by decide)),⟨(m.upC 22 1 [20, 30, 6] (by decide)),(m.upC 22 1 [20, 30, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [20, 6, 54] (by decide)),(m.upC 22 1 [18, 30, 6] (by decide))⟩,⟨(m.upC 22 1 [18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 23 0 [22, 21, 19] (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 31] (by decide)),(m.upC 23 0 [21, 19, 31] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 19, 7] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [19, 31, 7] (by decide)),⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩,⟨⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 26, 56] (by decide)),⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩,⟨(m.upC 25 1 [24, 27, 9] (by decide)),⟨(m.upC 25 1 [27, 29, 17] (by decide)),(m.upC 25 1 [27, 29, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.upC 25 1 [29, 17, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 26 1 [27, 30, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),⟨(m.sepC 27 (by decide)),(m.upC 27 0 [31, 19, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [31, 19, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩,⟨(m.upC 27 0 [19, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 19] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 19, 11] (by decide)),⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩,⟨(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),(m.upC 28 1 [29, 20, 12] (by decide))⟩,⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.upC 28 1 [24, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩,⟨(m.upC 29 0 [28, 31, 21] (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 13] (by decide)),⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [28, 21, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [28, 13, 61] (by decide)),(m.upC 29 1 [25, 21, 13] (by decide))⟩,⟨(m.upC 29 1 [25, 21, 61] (by decide)),(m.upC 29 1 [25, 13, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [31, 28, 22] (by decide)),⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 0 [31, 26, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 14, 62] (by decide)),⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 62] (by decide)),⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide)),(m.upC 31 0 [30, 29, 15] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 49, 1] (by decide)),⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),⟨(m.upC 34 0 [35, 50] (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 0 [42, 50] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩,⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩,⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩,⟨(m.upC 35 0 [34, 39, 51] (by decide)),⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 43, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 51] (by decide)),⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩,⟨⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 38] (by decide)),⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 44] (by decide))⟩,⟨(m.upC 36 1 [38, 52] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 0 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 45] (by decide)),⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩,⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),⟨(m.sepC 38 (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 6] (by decide)),⟨(m.sepC 39 (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩⟩,⟨⟨(m.sepC 40 (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩,⟨⟨(m.sepC 41 (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 43, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 41 1 [40, 45, 33] (by decide)),(m.upC 41 1 [43, 45, 33] (by decide))⟩,⟨(m.upC 41 1 [43, 33, 9] (by decide)),(m.upC 41 1 [45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 58] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 58] (by decide)),⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [34, 58, 10] (by decide)),⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 59, 11] (by decide)),⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [36, 60, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩,⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 61] (by decide)),⟨(m.upC 45 0 [47, 41, 37] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩,⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 61] (by decide)),⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.upC 45 1 [41, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩,⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [44, 62, 14] (by decide)),⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide)),⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 0 [46, 45, 15] (by decide)),(m.upC 47 0 [46, 43, 15] (by decide))⟩,⟨(m.upC 47 0 [45, 43, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),⟨(m.sepC 48 (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩,⟨(m.sepC 49 (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.upC 49 1 [48, 53, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 33, 17] (by decide)),(m.upC 49 1 [51, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [53, 57, 33] (by decide)),(m.upC 49 1 [53, 57, 17] (by decide))⟩,⟨(m.upC 49 1 [53, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [51, 34, 18] (by decide)),⟨(m.upC 50 0 [54, 58, 34] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 19] (by decide)),⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [59, 35, 19] (by decide)),⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 49, 21] (by decide)),⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 61, 21] (by decide)),⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [61, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [50, 62, 22] (by decide)),⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 62, 22] (by decide)),⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.upC 55 1 [54, 53, 63] (by decide))⟩,⟨(m.upC 55 1 [54, 51, 63] (by decide)),(m.upC 55 1 [54, 63, 39] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 63, 23] (by decide)),(m.upC 55 1 [53, 51, 63] (by decide))⟩,⟨(m.upC 55 1 [53, 63, 39] (by decide)),⟨(m.upC 55 1 [53, 63, 23] (by decide)),(m.upC 55 1 [51, 63, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [51, 63, 23] (by decide)),(m.upC 55 1 [63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩,⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩,⟨(m.upC 56 0 [48, 24] (by decide)),⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 25] (by decide)),⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))⟩,⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 50] (by decide)),⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 50, 26] (by decide)),⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [58, 63, 51] (by decide))⟩,⟨(m.upC 59 1 [58, 63, 43] (by decide)),⟨(m.upC 59 1 [58, 63, 27] (by decide)),(m.upC 59 1 [63, 51, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 59 1 [63, 51, 27] (by decide)),(m.upC 59 1 [51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 44] (by decide)),⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 52, 28] (by decide)),⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩⟩,⟨⟨(m.upC 61 0 [63, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [60, 63, 45] (by decide))⟩,⟨(m.upC 61 1 [60, 63, 29] (by decide)),(m.upC 61 1 [63, 57, 53] (by decide))⟩⟩,⟨⟨(m.upC 61 1 [63, 57, 45] (by decide)),(m.upC 61 1 [63, 53, 45] (by decide))⟩,⟨(m.upC 61 1 [63, 53, 29] (by decide)),⟨(m.upC 61 1 [63, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 62 1 [63, 60, 54] (by decide)),⟨(m.upC 62 1 [63, 58, 54] (by decide)),(m.upC 62 1 [63, 54, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 62 1 [63, 54, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 31] (by decide)),⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 1 [62, 61, 59] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [62, 61, 55] (by decide)),(m.upC 63 1 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 1 [61, 59, 55] (by decide)),⟨(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide)),(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)),(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))⟩,⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.conC 11 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 3 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 5 0 (by decide)),(m.bitC 6 1 (by decide))⟩,⟨(m.bitC 7 3 (by decide)),(m.bitC 10 3 (by decide))⟩⟩,⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 12 1 (by decide)),⟨(m.bitC 12 3 (by decide)),(m.bitC 12 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 14 0 (by decide)),(m.bitC 16 3 (by decide))⟩,⟨(m.bitC 18 1 (by decide)),(m.bitC 18 4 (by decide))⟩⟩,⟨⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩,⟨(m.bitC 19 3 (by decide)),⟨(m.bitC 19 4 (by decide)),(m.bitC 21 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 21 1 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 21 5 (by decide)),(m.bitC 22 0 (by decide))⟩⟩,⟨⟨(m.bitC 22 3 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 28 1 (by decide)),⟨(m.bitC 28 2 (by decide)),(m.bitC 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩,⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩⟩,⟨⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩,⟨(m.bitC 31 5 (by decide)),⟨(m.conC 11 (by decide)),(m.bitC 33 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 3 (by decide)),(m.bitC 34 4 (by decide))⟩⟩,⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),⟨(m.bitC 36 3 (by decide)),(m.bitC 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 41 5 (by decide)),(m.bitC 44 0 (by decide))⟩⟩,⟨⟨(m.bitC 45 0 (by decide)),(m.bitC 45 2 (by decide))⟩,⟨(m.bitC 46 1 (by decide)),⟨(m.bitC 46 2 (by decide)),(m.bitC 46 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.conC 4 (by decide)),(m.bitC 47 1 (by decide))⟩,⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.bitC 47 5 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 49 5 (by decide)),(m.bitC 54 1 (by decide))⟩,⟨(m.bitC 54 2 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 59 0 (by decide)),⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩,⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 61 0 (by decide)),⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩⟩,⟨⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩,⟨(m.bitC 62 5 (by decide)),⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 4 0 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩,⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 25 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 28 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩,⟨(m.pairC 2 0 38 1 (by decide)),⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩,⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 0 55 0 (by decide)),⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩,⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩,⟨(m.pairC 4 1 11 0 (by decide)),⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩,⟨(m.pairC 4 0 25 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 28 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩,⟨(m.pairC 4 0 38 0 (by decide)),⟨(m.pairC 4 0 38 1 (by decide)),(m.pairC 4 1 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩,⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩,⟨(m.pairC 4 1 49 0 (by decide)),⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩,⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩,⟨(m.pairC 7 0 25 0 (by decide)),⟨(m.pairC 7 0 28 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩,⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 25 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩,⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩,⟨(m.pairC 14 0 49 0 (by decide)),⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩,⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩,⟨(m.pairC 22 0 47 0 (by decide)),⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩,⟨(m.pairC 25 0 28 0 (by decide)),(m.pairC 25 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 38 1 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩,⟨(m.pairC 25 0 47 0 (by decide)),⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩,⟨(m.pairC 28 0 38 0 (by decide)),(m.pairC 28 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩,⟨(m.pairC 28 0 49 0 (by decide)),⟨(m.pairC 28 0 55 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩,⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩,⟨(m.pairC 38 1 49 0 (by decide)),⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 1 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩,⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩,⟨(m.pairC 41 0 55 0 (by decide)),⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩,⟨(m.pairC 47 0 61 0 (by decide)),⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 61 0 (by decide)),⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100441601,5100507138,9395474435,36243148804,37316890629,39464374278,43759341575,39464439816,43759407113,39464570890,43759538187,43759800332,28589718409230,151735020720143,327691245096976,362875617185809,433244361363474,362876690927635,433245435105300,362878838411285,433247582588950,433251877556247,50583172648986,59379265671195,59379802542108,112157434417181,332092513292318,340888606314527,464033908625440,340889143185441,464034445496354,393666775060515,464035519238180,94568470122533,367281180872742,376077273894951,499222576205864,376077810765865,499223113076778,393671070552107,499224186818604,27651248173,19596021806,27651706927,23354118192,27649085489,55572729907,57720213556,62015180853,53959954486,57720410167,62015377464,62015639609,57718050874,62013018171,230919187501117,230921334984766,195732665831487,230917037920320,459649822396481,477242008440898,512426380529731,442056560644164,477244156055621,512428528144454,459649820430407,512430675628104,477242006474825,512426378563658,398961164933269543421546572,55572861005,58794086478,63089053775,55033827408,58794152017,63089119314,63089512531,63086891092,34536232497912903700566,178141555494999,204530908565592,239715280654425,204529834561626,239718501879899,204529832726620,459650896138333,486040249208926,521224621297759,459650894303328,486039175204961,521223547293794,450852653797475,521227842523236,486039173369957,521223545458790,21745864808,25503961194,29798928492,21206896750,56109797488,59867893874,64162861172,55570829430,32174977212080062009463,208931102888056,261707661021305,477245766996090,490440443531387,543217001664636,477245765030013,490439906529406,472846644777087,490439904563328,543216462696577,208932176760962,204533591281795,208931637792900,490441517404293,486042933760134,486042931925127,490440980271240,552014705430665,490440978436234,481642737930379,552013629591692,34536448719079703908493,244119770468494,230925091967119,261713567125648,244119231500433,512434434576530,512434432610451,525628574109844,543222907768981,525628572143766,543220758188183,244120844341400,239722258862233,244120305373338,525630184984731,521231601340572,521231599505565,525629647851678,525629646016671,516831405510816,552017925083297,31947657378,33021399203,31408623780,33021464741,31947067558,31946543271,31945494696,33020809385,33019236522,26576785580,66311590061,67385331886,65774129327,65773605040,65772556465,67385397426,66311000243,66310475956,66309427381,67384742070,67384217783,67383169208,60941766841,56645750970,302267762492004626020765883,274910391472316,266113224183997,266113223659710,274909317206207,274909316681920,257312835670209,547622564827330,547622564303043,547622563254468,556418657849541,556418657325254,556418656276679,538822176313544,538822175264969,538817880297674,279308438048971,266113761120460,266113760596173,279307900653774,279307900129487,279307899080912,547623101763793,547623101239506,547623100190931,560817240772821,560817239724246,543220758712535,543216463745240,279309511921881,274910928015578,274910927491291,274910926442716,279308974526685,279308974002398,279308972953823,270508584964320,270504289997025,560818852565218,556420268658915,556420268134628,556420267086053,560818315170022,560818314645735,560818313597160,552017925607657,552013630640362,218839483159155665702949101,4107749085576597743,30507002302834934255472677865918704,379611858025047785011482866,2317670402008590994683928187125,3723878398533908715133967536375,290175845748689986590642424,35421892403824187412731,295012731564574974149791997,2416686261896018120986900336894,2505885644570463920013420826879,25962752021863400147132925538177280,25962752021863252519119547878772993,218841106616742743149580548,2476109802223759511185823535367,27451673835331179581706,275658258667057333818495244,394127675786517427570020623,295005647204103767823323410,30506011840789485172599468301488403,25962752021863695240977312612389140,311907879299243541086212374,23909610725211147211031,2416152857,4026765595,6174249244,10469216541,36780085535,38390698273,40538181923,44833149221,3490025767,4026896681,7248122155,11543089453,37853958447,38390829361,41612054835,45907022133,129756063437110,129756062912823,402469848453432,411265941475641,398071264547130,398071264022843,411266478346556,402469311058237,402469310533950,411265404080447,411265403556160,391706724319651455163306305,31289353326164871090498,33650536567599693697347,33650680682787769553220,394124871286943072905269573,33945864629959086248262,200133935993159,472847183614280,481643276636489,468448598135114,481643813507403,472846644646220,481642737668429,508035851194702,516831944216911,503637265715536,516832481087825,508035312226642,516831405248851,25962752060549764190503219527389525,25962752060549764262585005237047639,2357267556681259372349974155608,2476167837747515523381427867994,110874169691,86178107740,26714110299565811962206,37635807919851809476960,379619974628471217820340578,305892768649057683332469092,257527913381994995692802406,2079954478262363281442927645031,276870726549865660946780521,3179184782133857213496648733036,310730390442951855835976046,111947911536,110876397937,1399406601705811616492400286812954677154166,114094936439,4209126706414113260082641113464,461828554846805744978694522,473913975381508598435877243,2476177510334555939557612818812,494455678061052546466845054,115708039551,24339961177120203982164849943744896,3723878398829110705291095970177,158197117715687752731464747466059223428,4139826251733796529282320437637,305893211515041635553841543,116243075464,301056917940763964056211850,291385511383846930658562444,228513546299462681098326414,461828554846805749273661840,295010370147117758516138386,278084965896596592349352340,33650536567599694778773,3268312835528038054057002471831,291386101679666085457367449,102823137691,113023685022,2436495720376259463441191375263,297423793991242605182685600,308311653576219430940381602,28042366043830084112804,102284431781,3773395991840173693419877044646,696981374102783336584288512231770890441127,110337495464,3119763651097492908273139454377,696979375635865440794415236090395668844970,478750269027835068952154539,484784271504135513069195693,102285480367,101211738545,696981373615926277934134157719443315626419,295004909280271238586569141,301050571450086497807700406,308304126367774272855937463,2525627403204806843238224007608,162185370026511246986551563982979011001,113022505402,27747218134252147839420,3783299521305122794240196153789,470287788290532664729211332,105505984965,1938474340153056681989179226570437772317127,8600633083084023788327799076557257,67797605706495997883648211980384342477,301055294375075096216506832,664302963572076130396118206641637491347924,1992894264339822927009259099388007521128923,2416744297419774144189433156060,1881890119114936044387171766749,83086648552810605844948581005076337119,302266581756288517379789280,105505788385,3723877189608053071708579172835,461828407236833154376339942,3763492480381354750471275680233,10304702164991478401066422056653292,111948763629,302259497323744320362975726,2466254643222392118589914288623,301056475002715806500065776,10304702166201142054406405964435956,25475914823453546451572389402186229,111950074358,3525797111177821447951515521527,37634727005355653272056,301050276302176920407773689,114095002106,295012731672674566863458811,3723878399419406515654096589308,1881880445346907620353327534589,15416443854578416448524870759256574,305891292909408611736359423]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 916722497704283575747825250329156312109377622745427346670434919424247693618810628453437904842174013113492835600091865496541441266408323428005868847860690870602183269140019978383649610456252650461908475670214664323278540553931581744336632640170357928264202178798656774914339848746038281240775790130910843428883496388185142294870531990126996681051527124098527724321810197530261767012299817727072861267979959996418978942468330334968254376166203864319874589408733584505531621325474244399815754761023750248519062462955419020331652723640958538105548321261719692596036812999090818198235187061413929617840450174294502106087259419615936404499556450577898173938523280504355081494449542748525215976322151081735430841731191615848072765862551330150420085318042569177011426956941354936423868369333710681971748914244592712603618099151509720870538854029031918001019622206654140375158710162053411072740028155687863602409591475697746454424765315548644759323671041684145197539467035500749101245162228705555058247897013155323577406625573205175505384657847610441873289605314674444367739154266284217947118422549014839505594770942184100988504307607973480078835937670433111770376454532310830780207102513407976876433400721834316667295691123776623507062086142001756066481677590544524987625442371958334347662072961135822678183212983515247984813051729996599092509421611698726276412003292180829676623153152959388000864897168321963156869895896141639964022430334216544860521461978631997707031160535830895210535304305465256118355747547432290775364913231832383409851046050591642786174404479347995452621710538730351595752244738193861577651132058862394845750580874131717072183814578140883158817192484729843454298488971256454823520848409824219559383408123941063688400160128678192130185628184316032737659849734517194865855668138016576211171085235362487434572656345973226208087871083116118565817738330070553899141298085922388264672483448644016299419664048193465186067992370685273796095137975051909576496425632024136025385702953828180517627351101037978716554080694133250162553584991541643188702810573359405055278089225518326264867811051583473803564870038377667873263808000295544777509142820861375895963360949550270654000104625064972118180483464022510882321835246944569590131765123004993463426327924204323541267390387009978239427955757215575668509530849932051035016853032715503556118120815131526273414172046303831324314999855467948255175962763403094052609080819460832054752650147209167492722754203391592559669552888951147461422536615814378537054465656516804346182958422029103940594757338135537412916172855485073042520367738782397333064416728961626626453404125702473072542976199552133742381009358498685548334169830331470898335683106604553153906084249163582820021507869294292989420211716063304827192686656156692064197024190540366264353969076613413238884813366389514974876993948552477447760333686497294039113215862048786906672748786661506039012729701440000314986678369217300701487729292017500420006370255843036744533233773103630854671522687381215041129057961739675735161230672555006724663535848123221929397979172574447915943486810603582803159264247259586816000951816026112026149213197620177155276316242541407687665646396104222059499998998153760845643608580625868739086961701313282874245485905941158954047292515990566998643613077708182781608452414023936397637582232254308007118750879821915103262490547008319054366307345387640459090507557065056855629195912428513957076890060479646937752901004562477709922877924788431731433016902120556894411143433719186777082567158832460649007175931274790190991126057896000475641543972572763094284475389417264369784479403157126924819490447881134834752191085670552337171909326542900978667917402811418288611207294333099140484400388243061713465087871176768470374573999506010733390299830546915950492779549714320880092525863291879558335357039046432367962289730600627052287033741476403147425845955777928648413807275854683384443420760407691009468226953730797424279241778697588767250052002961006134123635163569338376969721211457809164776033877874725625813615107698733600902468914875110656445609323809658667563470448946762447097314590720787757666747769463696359678460743176155822592654135209327376562792372736894498874381751463292503793006059092189589445396922354021119937996564854780044281194944974892746732528765372305898322860225214167646092510256232995758101820461993515703532192786366978414608386)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [270832000265732524266361344,3179184781543543384335481311747,46773449806549502104435078530350984275945695023621,2109671086638305654581802668551,302259054529800367040696842,297430878405763610013012491,3169281252668854067275066937868,2436495720376259463441191571981,2466273982050450724810612576782,36749283289814641971729,302259202175839138057359891,308303240906033336071000596,37634654943360616010262,114094805527,101209903640,295011697718145550341771801,696981374102783336584288512231770889916955,302266581756288516842918428,304684728327017044555895326,37488324078818037895715,37192671561571062813221,3733781915305984538622387294758,33650104160455031427624,36602664210315653419562,308312391481982579375968811,301058836456188620449813037,70456386216624323759461067773664432697,115170382401,94768239170,461828554846790351815905860,37635916008439206875720,30992789678531565930422283925426761,3783298311641415349487571767882,116242420299,2436528362258832773967503987277,101210690132,30551104963943676744278,479958604479581744309408344,400169500385016218778800729,70457359891139638563532955323616924252,110873776733,86177714782,115168023135,3763624253738522702411986768480,3733781910583005487027845075553,2832560357779561272978568680037,25475914766627096899847914417197670,3733752895034952956850417570407,308312981777792938081489512,302259497341767518455140971,3733752895034952956850416652908,37635771961429442105967,253228318989209752806616308309103350392,696981374102783355927101626065835537732217,5575845155423065240348478011911237322539143811,2416686261896054156380989067909,691534197451419366315262964140858274222728,1257898213499594034883698889355,195868859424670205243167372,3723877189608053071699988222605,276871759909884336914338447,3723878398533908723922275439249,3723878398533908688737902826131,116242879124,2179035628556287330485604749984,250275687062285475521106596,3763492480676610742045980365477,2416716485631858351272060949159,2436495720376259463445486867112,696982703574088768684406086027454928884402,25962752021863695313052498836361910,301050571432061101766021816,158197280390965633489183690234156028601,2436488466673677724694029636282,102821302971,696982703330828645146361929322973008728767,696979375635865440794415236090395400508097,4288379048182891887775764714180,301058541308290038167605957,31289353326164871647942,32027223089113253712583,30551069137479882511048,2069166696128345225447508863902661367042762,213351479155282403686396023352931914448,3109780340941191465814249509585,3763492480381300654491941311187,3763492480381300689674971222740,25962752096817538850997489246409430,111947453143,3179160593728676871368181158617,162184964378319173067663356096038965978,162184964378319173067609205144074097371,113021063900,86177518301,30551104963943677268735,36749337333016075899650,3109852885197285618142229107459,67798417171261757632956485501488141063,257527470516024240295744355,2079965361398698948907810526054,1361285003911588821755758642704702082323303,769333010381210957001198682036793865690686092144317289,6302292206480938059111032496308167460659941033689950229355,2476177510334501825987165655929,305885979580639835958940538,305885979562621034839184251,249913038296752521422654154128566817661,114094019458,113020539779,86176994180,5068892916510053498324096424842727420536863476692303625071304704299929,6302385006721080186488188186970900061040919141757605942170,110873252775,3179143669062061910572315120553,25962752060549764298607203038303146,305885979634672033417991107,295005647186089369313842116,3793203032468739777818263032777,302259497341767517918794698,51628377755491844312617746791647560108466789778857304368911318,696982703249461283558143469057504709678055,6302292206480938026437278888530235144991414597571784774632,6302385000508939920821350507375056638084019782221015847916,305885979634683029876970477,302259202175810550217937903,461828554846790343225611248,2416716485041508486718147040241,37339633152170875229171,51628377755491844312585077690581156338600496532890858238022647,696967412583903376551116235834102146798588,250274653864471162322228221,619652952989721828516424659381986294393164202057143295]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 414356326769079346844770026059698148683608830721745255854359450583955572907130274411704256978109617243762947984113421727227737906232704771502522895369359333709140682347348813212533910300691554213890623758645174557308458644735299092056339825446744473539781943968269431934731518982916052340757208959156980475678341360119854280566899421666795304740924805281478792843732933158230587548407725033382978608948433592352849235556762480166102465821704801175286594663624263080493878320414386776766863819641719420353214290889058659945411226559692695686290595544139770585827929238206608277148114878473564783787048101626156763908762407960465587476074935163119603945215817790272253301268750277002982026932655634982399231883471487798034100057058903732754597405540897776946009373936378527480951135542758579660275585178028846373638977490606674011681441680178861057409744456283357174706908042070711126733402278595476418736913452658985284076133980369674141270477079740417825696705164009704919851760079254146985192130547541958183212604353369217340813987682520821668062219472218385881236833429654721156976574357304033251436733900905075720555789248992267718117839816012636625522112171068001183959528183172961980664860879000149044300159763117821179080133518390399032350750187936772719973811735322254451873543894667616206781864248564602172050138801923652945694753876610433148024980759986846657784674697027757201802537288368009155166036766444869520593475547978425703807809666081323412638029284069342038781464550964608320083379114503698736447451569321868820357548678115605069414781265474702208208584875890877151619365468646132180268746262973511984349257090079021415534961003382729488839316743302575785368999016607875545265757866166188931325413497687404947606814408411134099557512723502653172531166842780871512813238441322221320272039985577923911177979237951663794012296511742510932964131524291121358881970651848262650566974428516512267816406587671187233484092153057401616821061259419984990382650204290890983271611785572956313290517461978917346793770243152761806931983998507640492856450038607866710517358947409930167650226016720494716716053511778487896469929360521060838025536094949451965967129464025670364586941858526082065472755677616063026973106240912857503116358198163723478883705565270484624754295211192583570052748455801483187621910173626360183417672104554912940053024004501288211834510158152030279116687586193407906563679959891108866109537058210319634320298447464770817744824938964938924552403438783882876494414003945775909954044764150734100915675599881569737018379907769391992291443018431793234521709948821498781796455622733234194077748202213674921237845704087153266015849045112919108999669872712241980881221638762278444394221941848123021511843910944413380251585872218293219337047669724059718430596014697624948600606182090604744414118150289167545477012944142543888359004777850783903038631997228380723911993728675381321002338949485502693404561262713631096350310961957855081391616391144310829130171935707189317409734545819919751198178009792861565048787040276012056630399696015718016652248242025829888755812232968849744993881781812127397928431914337314703060456593683294060879566726660633964868377717889685602438328108675293604699163101243430075961024462619616676127088086952120978457917849948797563162537494013)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [24015571418791378817272311907095566,3723878399419406482655862363157,2436488466673677744486849549487,20852832872608580061195873502106865,3733781910583041515824864040200,30506011840787714231125196656088373,36749283289818937464260,25962752021863695313052503131985349,388084079850297972158830022,305895129976429694563030472,93911472059502274191776530277221610835751120180681,28383297448057268208642854738441548702088771578384290818076743762814735820,305893801864919384413312462,34831632655246777521616,25475944477188039748974511996179921,111949288914,2466271563903663596975080740307,156867484428278604078075700368811660759,232516745824860904096743225954369078162205411071354737420885441931264772052446,297428516934256594264888800,696981374102783355927101626065837685216738,83086648750900355681845256572353123812,252695751842387430690395622,287123632921345234632269049637967238633,2436545287220325404174139561450,10304662530356268203669955062044143,30830530401702795198825277953578480,84416120135595684984141948115236296180,489630011036498777707058678,3723878399124258614864468776441,3783299521305122770042350179834,32470161148251430589948,1377629194593440915545604265296652741776893,25962752021863695096846731642181118,30992789678531565876407676504610303]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 4142029044004196976848224084794514777747435866664020156467979360699989015175113290616800612869389311624809534399404912943181647066782708714479927984509401677562014320551166690286551507517275907023198300016685459157566812105126033830585067958474668372431737642054293469085800021706800096592318808293247212796279635097542479569750871056460478089941095419029238385818151947455748599820435923910011545818498978257024218348278867620156220097164213014975705851215919500185054508270079206700852464005013467594047588655543063825213698571551376682689679019965619363081030465578266892732813656864931198146597108954715126849567627637832396486099776437700009165561559545723660750773980344863446313759004452598890118888092631997036190789134519348408103617659909008300997367178261424316440900608307558040235813471929175852403065020289567265284102825942294719124013547719956643535953485588608638235109907673610539598911819221433983267482269758922380289734288828323362061227395676002685340654313119433086279132910155483653873551252316963971249318763264416816906522761260549665871381352365353996642406517491830033495550931191016154404812308268146710790399998541875059979677277861253376274659596653159976930950097792506212422907138478034136002778914053356399388310254815732428407305575293755669602514254218854284525882909632172605859433400853668199954570046654824277069705572736426062007513483697643699426685219235258961374719063328052289128409756799032071684386333251567630229062181841305568160853775080788609349630020872790644782731056883263581625974640441670184647070805391247809155573854898118853239601835149958520485365897831120573612550149669938429534828288925714440021450544473146346542078447316664302361432762960431537915312152227832522498514979664518344001569631259563497829079536434315947129943097497245977768128774820838271234148438500026410528019965863634427646528052425111800465365793915159562223952456484925463052506899302570264191621502009088233053272972100205365564661521986190867245749549875992000764330813732471092898814678961393043094736897274787971592657366317384112817979348010967578591544837575923994007650601392754490270286005273179914243275984693463129322026415248731895459735086159935487465359424729403508805822337011759763842862059152500153909437017963514386550516391436828639121537610284677864676659673824765560686133027123309639644591141049340702189903134003026817280906396176966194699867234939941442951061302723572486935774122312209387613071652720377162955979579164548801750826469612756010937016212564592930494559434042609262229975010135672450311680619778816134092292853918808889449222899986405796909214159946025932458159330392105874383162754751936320006187224935896265835033022935988553531419729159548399142086020182425991629580577488197605431968050235413581517666554860332818894784249145704081187932767632511024700607472367636395636485867773850410138317742156304610801700173585205752538299021576138848147671630716)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [30992789678531565876407674893997568,2047375332365407684828060050179816663684611,84415795448678549124518348053125010948,454574999821002989960435207,379620269776376397172643336,3783299521304906568672933287435,26043881735241000870702729293338132,85080896283817780883480220993607144981,1257893374844260006642536715798,30992789678531565930450872033056321,696981372398555814073007249196632555656776,11330118072441123133301124215613253710454396491,3763492480381354750475570648797,3733767409819642805337719969507,696981374021653712682104382214966485325546,6106022021000711980665077960167174823942395885284387428088,270821816563995768230221561,307094462660377884779878210,16771543419802633422976904548427954256939882310,8578357881233293776682005268013754848521200170120030063388282467367469297065000842249893068445571,2476169046524950453928337250193,11330150730907147903181079013224101814379779992,4716002118546809327338049692337378220712549301475399659115347054870701401768129495626836590781969754382866354,85080896283817780883372101615322372022,422942683998660961331252948814094912466117463970996522452480464878,166172891318783489594643439000368781298,51629088914249694330912811484050335062065423472216409699031027,2436495720376259463439580764148,19959772940113096557003625862895606,23909826915584906827768,297423793991242611088889849,302267467254038449236809723,37487134778853996599293,168166733312460863403999149590789298174,275658996482860662442301439]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 96790619606734214609650838118285851414281930023708821817897464045860527440329679506957983331772516514935482578648151416151722852016885277602524144733422881744892223010992815803697588856986230675757530780313760459484145451491250187639390284108788656769985053229163200560787105811881097692344640427012610904890322585975922925818527292190040335350407371320464868337529884781926486282336323553146361781511012804869157157972215720631669083341932270382186809433715492903815940903552177692915873574907812442568595406629599384788904454308499882810186211724930480026107751820147467838273285737422729627379857331226397370075239565037049217309282427455240317390099220173488926587919963292477053993613035352655014811313293131292331395089234321379868824487946622842867235875763946636751630387917679452691980121763738310984496684018133111765019728298979126593752032449942676527461272413560089115676789274577128439557120063008488632991810029749971447947454887817458467921604146777464064270348131945847784961823680497798259830112725367957113231870855121661124977798399825765231599661330895741943992032433251334628756005216017929416594942727283586446523764891406671028990021061649679262544156468172852884389692338830785896168189495344847198486401740067110790947354569890466047285660796072051455620714611149688067091951853909988197066673659787681021609584936492466026871503094448428622101352845933714035618124749714480366624852808231889866791550310130826213536562877503844898107040243541201558923843216460194773485661130071653759573964392957555095822405747614330384121615028001597130742784983668688183636818848745723104540483955135274701814555274879696995756395786366359854583893610051256222444583533944351446562449019954168357634581612126112915769532578410445171518226762407491276552863118499640080312994778052920499063591081682309022963968255579764212738547532997068352962841640683417873183215183132764849393697425037822570965524218950388321640666876336922932977867928425866468661899664500148345558844739348424510753921965118203406494721413461549934227144429742723390967056872319818840712533248757722782103652634024583421617414198367250833527302226822586093717440918611176659348642425226940685835793869891397608649292620535033968004626820147315625655529855727573933557988663855924937673399368046475293625217973597818607193391971058444435901862268545838467202180621744047368165082466015307320148659864478966151723721686422318606179805825494900690818784458581444756948831068396497117950101413325951813959839578804492744304768334315972042928440530904873946677556146854600549327827251767381221740329922100922590075147951574822370909697828334574542891540844376152677923756504083445554815560958008010404024065884742639712080898417736725516417083267102070615383352870724100010201796712753036471703297220210302220814006210208205293869257851836075528201177469972146629023343684551845386627427796895419334162173908186513061784339352913166)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [33649779844097590302720,35420667275173707651074,20284846164662158320711406885869573,33650212143479913584646,23909718829193849739272,2476109802223759500190170060809,166172485690399667443894345174160054287,696981373615926245292694270235690526578704,383168100815253521239532163320635263188547134939371537,696982703574168056086794574960264980994066,34684040540910610683924,33059484033738884519958,257528946796050265823352859,3773371812585659403318149388316,1361288325845743537990507529104133618472989,4540129834176256031,23909772878986988361760,32321614270791040505890,37191986873674107361318,256314707179050564649097255,83086648750900355681845256565642008620,25962752021863695313034906650056749,696970071039894946381681397786508253993010,156867403239209395441178988403123951673,2436488466673677744489534003270,37191554706249824999496,34240472037204135483466,3773395996563116707419159271499,3763492480676610709047746140236,301058836672403184003356749,32026394321216353146959,25962752021863695313034906650318934,37486702611429177890904,158857918561147557048550592048590428249,459410703171527897864083547,212686865117708156677037263273415973005,3723878398533872701722326571157,9991746614346572164054363013104948250873403542,25962752089563983969364899496499351,22717170368644487329783666496936112,25713975909878090424172492886216156858128512867326887842748611,680637185043761743939122031412482794526998,30506011840789780536690616122513690,1125473186451626877995780006771354576774523099680020773,24015412928616427339378711030012198,210650096543887342189277268970069259641913042554592527318759184707,3464771154707357105463347872126148232989901100259521766094322644851012,304684728561435151883966789,33060384698677232179527,2416724952245188739340851321161,85080734133502650030519274997690800458,3464771152899183910957916226723288964423235095870009112224883614718410,5709671416650001142840272022768066078206073291,1904778086202236609524111681392939664808739968330292704340814553485209633465244159]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 67189979015419757569834542987827441654396067901208503519047428190351643941313004978138092069776981330859344166347763754889844450349541105413462196241031425150639008110651350998004756046404046110357968360820726863648619495835729187486205448842669526051581273388203864463087978332399727326234303674641563376486301287445104959370154322082957590009817364565638136819535010630752973848122108376484892789872375920273357500289946546854576823895372395426437165419633526779498579936432521848933291423938385163500154729693330065501119514840416904853116427054028356249258481323001116481820565906218724073242403114551818088642397139166907129544011680880585968145357253636921780722969286240223709544344947069799085785584715474038025333980102777257417410481542737598699215245209824429182243515580150389151807991832393688084975144908746362836755722883772023927632551457372929557138526322420286507550788495015591081857317047674642838828916995910787822327799115738118752937002483661707462935573702149778509956912163838640381625903595509765093860468644562268822183749688414900510751668089170018101978069510221799941239835770677624035090554818508703396921165545459738529267366291271109574942926336780765988395464070570606519971765621924371569032991493198672916974499252053104720927791472593845306597222314358703045007123220437049006909406426825278034025476414288167906629401791739993938049982520145139507076316450397665705985736439354596179973663138576989059995045295312609647806937572350521799729130905831938896705710505645922961502824153339035830223806767206649235525389730541748278743787982316349425588702231890623953505650125796181368342233983321656725619452390965502416754080635557014044626600456587436086930347197672682235978503101611425074960609197477793779387739023955106039353277210327626982901206886914596511133168495838070327236335858266669305317714974303497216460396257743062281776359042613371116582093755347275829140857828333715562051175571915878047274498596402712392889493943443058937692463321627346498591429251743999860252249341732351310703627865848616366123889949007056703057505563554214025277115401139217012321820877621414349664448944319720231259037295816667766058389086250457559258859010726867176707332940263135732311136490221787191116627182766487044048761272413614859939134462295664687811468640749132922875596954721141594378521889833188563980349334923164066352477536677842104745068612242194226920552238311680047419343674284635161980834407352491612630959128848744061150616418147730519134949052094235882740113520235880436916711185307055913202882691437538359591826593657129363705378436203529804405327863267012874471301438095684495146709421448190498379944402378057890043382907205113960511335236118011651408798015221301924181829268893618907209971532598037212889596284742266514636102908052368174377425852554202652612364550766771661982324254529202565293463815234971695235059468093411076601622310566957800295199402529734807440224092860707898649404169638801998680431930328617312917359776162398732097322897034693909644157111733579417436)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [25962752094399687247816819125557764,422944692818431650386781456430458263379166937969509104759122205189,51629113404246428964977887947714346995575228301154464761682483,51629113404246429143383849535959332127860974482341356809525812,422942885233841153212249622254554111499821963748369939337078676021,51629137993018020695022939907123897299616193803787887575341622,51628524925955447460551418251951157603593160242716827798772279,51628770125240159304171615673674191714499132319332832472504888,51628377803391831108025523136012413703723248328345896868944441,422943085953962145693443995251205564606038603676247633998772476474,422944692892006404683719537213297905768641125879241416791607777851,51629113404246429143503634912669724459486677453683835610110524,51628377761482540282322350946123942935988670602803702551321149,422940876193436009812777300712949352282109612760347107791643908670,422945496459093280824274188880364949293828969854427782423348255299,422943085953947176261942351679365083360278785707152160606853044806,422944692818431650387718136746737674630007741637380081056660888136,3763492480381408751883483224650,422945697375388661005605008144932734914942062307348349193400130273,32174472690159508331235,34535655966782998518500,33945143970446965807845,34535439789602838223590,27451890065298370403047,34535655962384952007400,29517817271173190392553,31583672463447323908842,24795162540335207422699,29517817253581004348140,30108185121534821669613,31436639013189729229550,302259202175839138057460463,340930363327552033328274160,442483380261475680100227825,336094070185633119124134642,319167042135229309839874803,355439244482743809409620724,423138205676134613663030005,305885389230775280165755638,282918750245189330402220791,257528946796054668970466040,253902021276796855387790073,297422908529495076428684026,308303240906033340366494459,279289906697023172663089916,3464749759933990641988685647541798936838059248267875594748497772190472,297423793973223807016082186,1257898213499540007081870236427,1257898213499503969488221248268,3783298311641415378067088448269,3109856503562975099229216086798,30911660032861337989466484223646479,35049271596843900279592537636477712,236630168396478300677392952305434893073,493257378863210619048631058,4090301392622498481251604568852,4209114615680069486109910997782,113023032087,105504414488,475112864947218479671548698,475123491568991181428038428,484794307758040261008235294,484794898125908214825687840,109799381793,51628623005671524557481645677324292014425974250113378582567714,51628623005671524557481645677324212786263459985775785038617379,51628623005671524557481645677324074136979060023184996336704292,51628623005671524557481645677811089651954242906372510999419685,51628623005671524557481645677323955283848020040172653796236070,51628623005671524557481645677324153365141574287522589880654631,51628623005671524557481645677324173172182202853606988266642216,51628623005671524557481645678460126759271096359938823040572201,51628623005671524557481645677323955283848020040172653796105002,51628623005671524557481645677324093944019688589269394722691883,51628623005671524557481645677323955283850086309711484126796588,422941679662461129174889641399939200405626195189974551138829376301,422941679662461132098428182953152134364563580819234052651336637230,422945697252789027237031233327131775849399508501749245935265028911,422941679662461129174889641388639707756155020383430143669281758000,422941679662461129174889657739474338591704562860130939220161502001,51628623005671524557481645679190293505002556495200924086868786,51628623005671524557481645677323955283852595066905508625816371,51628770155177194092291141954769308931313062232239796032674612,422945295518277962489462347836608690538941837322434715838670215989,422941679662461129174889641388640356793262337236883709981323172662,30255578934535570725687,34682797512225863113528,4863988760683453243,6302292200999905424022188292642395097316898944182436272958,6302292200999905336909236692198956602869685492862567095105,290160055173617910392593218,32470161148247404026692,3464764571283032544922138511585367172637625984013831799816281566518088,3464762926983629699092271867643995661174868118674244142335142328048459,1198451700629332496592531135311,4169536812676645655879899421520,295012731564541987458784081,19797969280834683930549271726267218,290167876593017188353743699,422939670205163317113745773076913672714127260636575020550618127191,166173459780896683451945461498086234968,291385954105665107338074969,51628524925955447460551418252762681768706455569645299289070429,295012731618624756815862622,3464738241000232243923334510346348199015123453921230499063635085925217,2505892906980809614469024881506,422939670695588831877388174948704617679353702338965931602465823588,388084079742198385351596901,302264220284781501363100518,2060145022143449308805405612903,30506962616218127946426125511301993,307100217017576215792098154,2476148492572930182314990345067,3819512132756708205,25962752096817538851023880478268270,2416735833167861145145346497391,127827554238124694510099167166950095101679762871521651596943324067769325550193338121231218,2416739461273719756116578147187,4576066273292426101,422941679662419220615216170296805193879976407499090819230685502326,26043881732822558899625518589287287,308312981777792936201657208,3179136414621700494063995329401,30831778316589461103425851427265404,232514647329971055716274651206969473178323552071310028846236620354391414152061,256319725251937743998360447,270825064199759061132024705,504140958497269177328212866,232515751838598752456238354842332132613638570663166141721700566868394843085699,28383270488110199274437167488521261151126437628012677059423225173574458246,422943086052041860309039288147728019457536441259707673300079778696,286545674791597047582169994,249913038346299138246847887147439758221,27451007124446385707918,295011698492852656843922320,302267467019816075650636692,1377629194593401295419422526826369738513304,1881891329073773311748234582938,28383162636802588093784072798190119719570065626350562932968269053666040732,2476164203885642158507327036317,51629138004990642286443658201293458677993416198953979822250911,2476109802223759500195002424224,308312391481982578569747361,2773168248785530329362929949602,2436525944407211570107343936419,264782796933714012697238437,34978161647371867462566,2060145019929785945975989377959,295012731564508993519983528,270826835087190140470205355,290175256011325970941254573,166173297343346817027320409715485776814,696981374102783355927101626065837685742511,308312391481967185406958512,19797929666752836502499743209003955,16950613574683404086865992612748328347095571380,625367261009063525255533205211560501327004936663739599424392993723,443691420259010822885678012,10170294133399294109311005329425288599973436350,212794558696989165732797375,3723878398533656513547049147329,31583672470044662275010,24015571418791378763220315990956996,696982703574019444042058530777271878261703,3763492480381300674281539541962,2436545287220307378776486648779,279289906678997778231401421,51628377803392927234253521313201066467347785540610638818352078,422939670205163319305998229073268212387880949650062909555776723921,6302292200999905456703252410899290483009237767574005259220,163513705180270131314024230653755333589,17769470778161000238398614088031191,34535493832798366833624,36306615475246240865242,51628696595391232663365071747211552942759759886718516977769436,299847992103104139846982621,305890702469599640033041374,307100218566825491315858401,3109858921414632362678089489378,304674986644565520563870691,3169340504202357646005953633253,19148892559436573398894741836930022,2268127411667122595333709863911,593522905270037535316515603550956085779432,2831228796961461296053546732536721234015194157999775204918080143399865074155985903,357857391305911442713320433,19148892559436573344743789872061426,9612937585880030404177053209725538007038655396531092528121,25962752021863400093065538874383354,4107742508908420091,51628377803391830126743717124397243966428014710810578315942908,422939670744652637717238028570626794996341808925431400240814267389,696982703249649489134464017534816590240766,696982703249649489134168797501668012825599]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 13929185978414132165655514897372247212505588922878370231991029109473482592420873925401118056286315577970901715793530551645755931067729196194755657439810668220234037974158092776472211132901723652798082304878236772219691076773968619036390390935442210596979187979669837380495478020051586148723024617766166434776292940064866401852368358858164456483819626190169096068159550746752742876745618794893836068182100699530780393288055936699781877453580843596768851036315258612454828979492098308650276837500189178193859503845885530430467039545762404074050437829900034391746758622258487527628285557771399907304537919852808087913152416173287669732814998519029464049842470493375428370883129009706129767746997831420151357237324759714123956569260293533583224775612168511871141560908034000799226641680874566335595601127327779100729345521993836302045968681668776715661810488322723033621796153914222614388279128882008590205605373939770321307253362016703616683189404780921826959274459251738242626152176275694161029591627876374078239925928262930566198604616116488919863419258797812542718430583046591940552921995490306428116911943404440013098096085691572676667840547139692337676308101374817779261573335713108326552684418788406269468199345476201376902713776409359874013420271276519469687353908859865654032062691272525905659265801340984289995069811397011577837245797850486987314163482058941945799983382060620933195798973037878289696796775473466520095205887058168386496853035273070259122955153106875283718878261721646980337276179051045114990049261508660976978274561765909182473291119087967301881599486027514603169960395444730718328494162177182902043469240582258972293965716303956005938753960652899433332181531156835877225885441539337932987425030893003766232228857728929284015483474663554085376343822337870261024223976957754513946187372910773060600003374583361926395393976023107493884421251348454722056225358231318065105755844970377694582222766864686888994200590040888031536098488897444036234321518109997896578838865590044886933457921207349482898746626852327969886946445292885896812780029873891302613291735211443099449091313913076294316955080193347083674853422171145793393386653138062257845317531728173481147552765735788841432243786167254277397007499114648138024167556188862870030493054457791971189025790482423069615707050880890989929613582243378910350174847238298135666986918396518161272607831466010286834610755542892109831746695419713478364129130336571846112876655220587488083971674477024912206262789386026028789738427933185113431870717502092078896430063728380668210828389566152074467778653179744319936447854090796561838511615152071501010072512599536210046118240340931983615238777531937694802253671818562693025785516583171116471659379103956169164741099473193935607559045143308102499179878666064508895037467443432331254742615741319998735025062856617568444874491468931608612284455163563340866674166582032748683223731426699907718884084063410324261698467492948394869615120973471439440827718331806797480890558097037836089611551926086316058986645593799997989858089328343509848848313040101551306974746562271007521220054764649265665670975740460877332232344117073465470734361783835680519938127845299349803716170792602040735601350608442750609863450594815011271200272328030863807254659576175834359082077583520146793209176516852394099989553168500404476896066993379638289760959597622001873016296914786287890803091859328918903695429989120250820909494935742093755859437600543737227816409218262471957182008573921461397205963465625838704829423046949298988417011367868683271693585)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [696982703249649489134168797521465664576512,37045314008291889781762,5397357526731373475494443725714463767805500420,295012731672674566862412805,32911838036754411625480,2416724951802412882353000193033,2337507670653596706381431479307,295010370201160965587344396,2297893588806168727225953852429,1388516896887678726222996641882120607734801,275662537807290264305572882,1350403942564537833399225782042702287707155,276876482852898336196402196,1361255759516408360197053730528824851635232,28383000850790494290114348420658064577330917622759964207827511232364321825,3464721778320796000448819058479100107291599675298941401988083689495588,27452052210267646139430,36455018197933184130088,51628623005666408766484086140803059162925027926829008688553001,6302361055265801680875157768917503484298428167577616555051,27451889966313866501165,25962752096817538851017280992877615,2436495720228595419067758451760,3179184781248089192591434488881,25962752021863400093072131648691271,691536856150918650112532729344155108449353,29518339723916216671306,302259054529800367040797771,1904776276067405285494823919787428246914222616819848826563231175378676305150385235,295010370201167567220513876,34978918342278345530454,2476109802076023400422259465307,25962752060549764262578405214035037,3109856503562993133419739552862,193451598171349688572157023,28042438110221288938593,1361287663909043520254777381361671472127075,227305653569578170133060708,232515751838587233321686270007477696152776589533444520954239693346944037723237,3464749760938326919651649848522538769783585161098181915382437354183783,168822178809387606603971444087015480425,31879811277092125318251,51628377803390368625106386221479079895676555559959719155375212,295009779833293012843764845,37192905966481298562159,264782796933714014039350385,19959772940112653781115855713049714,2416720116099134423836301368435,736385646435851453441022134830014390995975022057888890,259947093583189105867267196,2476177510334664067738701995133,2436561009897618968197820128382,461828554846816746537983104,2357324384901914691888170343553,123626479682905264308842688850356739203,290175845820747581702446212,19311171596153290128352630305922183,232514426474104413463831248147062861275047653308019448958716936134016332242058,301058541308287839143500940,307098446706524521676905615,307090477604956506113711249,51629113404246429277308106103853463308700987089574004645993618,36602375944750834130071,34093618750726335110297,305895130084535885419650203,51628377710591225501220486947420416262164857142455999491513500,20852842772501821809555395412171933,4143813095423581342,25962752060549764298589608973474975,273244834714925284021345440,51628377803391830974221051944828674854508938692455727833062561,15603949493767832455890571841894520200170403876779380192806528109936408769631899393187,168167626213903181131345639724951936166,10170294131405127547544232321971071191595916455,3773395991840137655824617053352,696981372966780223431342817348940668378283,3763488853161210035830299434159,422944693088177806535966325839872249830030313172937045830500916401,222466703393909317098970291,74445774203715787254945616538280205492,2416716488878863639194500734133,2416716488878863553430177356982,33059411797997385456824,5709671416650001251754816520731342320740637882,4327282089772413536474130110647077138121460557721512021107897733946558,276870726549892051369925824,257528946742000473762340034,3763492480676610709049088318660,51629039844453524288275353633413194878390703081839810456100038,28383000808004161801074835921526900860443096760118692858813989104158809289,10304702164983951444838244588395722,3723877189608053051911195860172,34535439789602838322381,85080895838114635599865756829499792591,2386991415807583766335438626001,232515751838598752456238354842332311068613447410726369446965277692534176652498,28383230039961269568474096657000111752149795746038662545757384656423263446,295010812923025336249752791,270830820106540948193811673,19797493857452180447155474391047389,3109856504005751019983640272096,37634781048553328581857,2525628612425774347648218930405,631635859755516942799583184777927449517288,2387036148129485328603557600489,36749337333015270104316,51628377710591225099779849454395033505326111882434817239063895,305893801954896804196719961,51629113404246428964977887947633197550119993053374277370551642,28558900518836120726619945607929183,25962752060549764298615998326021492,51628647525590677714315078048210392648594548217255967073803721,422939670891748261108668039953106460004800550122589308129039916509,422939670891748262570660293678377051917599168640870591738104028651,2486008486096732184740089798128,1377619888049824235332155985481008760364534,168165922332988157730297951923376561657,957896682291167168061555064985330820461623057065975291,1301324852002071373330641168350760670633471]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 377106014542496307545836338143710035928572923430354285208477124063944569350973474089121549885312603818369231024165808431254042020379987700578544077337534690202075752180525895038191971995518110676596017470401283216309419077989390457163609830712924772535279587020624765907469581891664149818421886491309559121933203888404006896590782420012020546833739410984030737446635823660300267606304198378961331794025978304318135663612817654074438477960385437366119595985561614658838177633781131640923568528439041508279767491451178862735780268048561096738329258761121848904482788898586009188999264884527640210972911249566035632325624633089694692630362715074626186743313797031744185914705444689094310896097227288861234289442124743499863531304515464626498613862658708784932143072338336621727126695507260749540679913787749459342434026869015871624620434354192034936468530505550491682570416724919438102887943767952184447807736730302860509094138999239088960314633430149212612094437470022034913045949014747266486063728897390213893010667058743519075575996205857924841987679012692794006992264677209710269365254856880719193499438987659824751454373061514533525513052049583552978939171231825674888090545526803242287966114864136590710657133356721360290663823131500881782837500103341890829185818351524581399480809016298904619651235561902172025039400137076169639006113365769767153388186543193190070413386055105462658653486630907680176368759814431282678601426943821982059262720405131214196885625039651090615676352062834258971853524435417386760649925013006808108619366318582105077109323669466974050227552217824812477303871819044413982943390885687597266724186069728565008803663645135772623346863081074442453340107073429487508665394233553319874545367682140733562539904333467259399735924843905725824975879647612947717267224090033585251265347074316663785524248458243104208789523389205704042434406859369092803811897043072898383328499756949496713059971304722144501471024119928829003518399285518194378181600563174725521696626869310395148059355546053617556160624922469697233247760629662173223737552673600956829820304741638841423468553662241351543307730486317108765191010815757770641379627161713176660268448270319243451085631107693756659855931258878437506948041730326157429544279682085097020425873543845183148474684675482926760814639475663522681113942210814693025080685850089592077249324478712593307941820849170853367462694221702171565273652100720787732669824918594926407309733465193830371596535039560532817855773259527816315542170414525551466229505046966172533910517228810113540103565379476722505558903486053236604201978950402775739405496095105408801988502114235478374697290538519480643859673575808841296707557080193309587982267648634282487285617519762987254297756616028850442975665013699956895373825059566614383284195692205114704950929255495635409083115702069588523456627455606707315088586168141791994807435314047726650132543044251108336168946015900193163513827277391149983703859290182873416690933561983810034051889453057090247039241639480904820234495779415090538832420796595601763197673603322392100789342555530216435147776049169403244411965123245951376709647516038611043942270177866318625652585900434751164869128647297353200350266651370395298075327810063575682896520430699004262380445822140752866314448)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [6302292200999905407687969904100951401410838154755867713110,422939670205163312729017842743184032769853014416075399672437710424,217632326569434120623267417,305885979526585640750292570,308303093296051953671118427,2387032521352242679496432885341,2416735833167915194939288624735,4288379048182855850182652730976,305895130138592277502959201,232516304045701425855496849844293763759530153398800625407200900609761854398052,24015403015424706445376282373135973,11151712112846314364934975364545932863846325864,37635789863667294772844,36306507388855183973998,2476167837747515523384649162351,19554233678300153756698561294376560,2436557382677474330519436205681,297423794045288006176939634,1361275700532760972760074446187065226436214,9087618902005669670419954672148088,302264220284781517201022585,34979170576848733150844,166173459780896683008791194393155673725,2476144861367676229619079421566,25680714304861597834880,362686601186334227162308226,422944692891991435252217893641457424522881307910145943399688347268,302267762492004611255803525,35049241881443712377145271124762246,305893063778893483495562888,85080490189924980418096507144166088329,34535601934582855081611,36159653829664943251085,295005647204103770776641166,295010370201167567222087311,3464721783543467243933806635836265779866001928107253282761075900849809,270826097397764715659140755,2387036154918913922263687667349,74445774203715786664649797383481400983,7871280268180496024175118670146138375515862691435361017523,257528356446190115056557750,357850307612056555664678584,10385831803406085208803622436249273,3723878398533872664338930376379,264782501767774641478082237,422945496557211908652695517539212590111359235896791694107867389631,25962752021863400147132925269548737,1904773562742534380062160198540547870326943911922739745476609594544772485932687043,297422908529501671079780036,247858867972308196580269864,383169562539881979214369774700025911154196340841586477,2069085618170064929530969865274179095797693,422945697007550820178199297062031457017463619387947947693488512962,3179184781248305345582339825604,1383071049302100764715616756838846982758345,422945697007550820178422402515338436479156454022561371657793216462,232516856158454157942466131711294693237840069531428904404136850076168214585296,3723878398533602450560311926737,422945697007550820178243996553750191494024168276380184765745373142,307104349142302925967630301,35450834008267828725444010648570090302145115728500782681341848702883766259,3464771151493235817665771313026505793132669755820988131530781807124473,11330150730906174654598144609097638187780841471]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 848301500336494002461328895656378503862544474510975038842078747425024893622778737676942088173445975371511812543121092408461445975958881647932078429791981493540201430747597849950280872967420212906340823843935008157337468986088177274598691113580270941676854185309692843056888219716684216474587389031243336958228679971570314661071296089618609878013734748585398929654545086640259844228702954116217462305754102436803220641246559697761202252742816471829192007401765840197726193280992117079353452326714084283474642085373378026675096942581746077312962578557725168943602230234791360333740196749321756305092742578544988246874364049358478813199898603838867484757212422091722352712157146880300225236258743344712253354751623368442942943844255282123688844837779389306371373285349758740753795718587453806196007488652515678557849247690590434358810703507548997378056329556629174614104409626406567033904122804994151471685309295573831160860108084113174893284989476745460882018461035241483429333552653954894502077116350175785375383158502668767550109125216053953693246793811982400434084028747183301764614789035796501346500475274152917357514711033992919427522117532130269596595795379127887339416857655025273466842193091153594370244459707209836047210625371939387537359791591168071877687363293155402567930908443210014541911143817974746996522727348020850654852552216663781756270502870661541840947008239632179114566974755712124979632797330258500080860597843621272069450303578446903223334136186606858887178572510561406290358095198125507943624409730583821075007473056183870339715758084855758179891745297002495461840547110988590854299308644609790271580966404309290131026291110343161011790451615639649884007011777321555768747646959783847975897673834532187270078981382160874115260744113990408174856711274787367634991627636672534740102315980545099457635221926426258015820493709050951240066172372923921050391270731614050586538888219068034130190462414344830860105160420149994597723701279187560383884561241921043556421356365337304051494940458480848281546274907447105923821688559006958515715874048520791736663137655307936916851293865085433013887310562638422670623703277969212214113351180480751186585469440784094364721294738574439003750249263171145614816223523190220800746745054710850140663129631806789844460884190421170234992513298980076227805642805904269894489543971157839192409852756004432770075217018620746236736316483005139315643027484012755577790200791519521253955122414239409700875707051348314645212354181073517637038171346108913223412492758032211182123388904836924504457341069824620825803585015688447572816279039914207030886345849159363911382448389587279930119006485838703927909147748510447142684606250553312039710116168063741491264790934449307156326522235637133493266490997865227953594805451549601420509237129071700305031126876972280511675828577879510977347175820041513485771440752766973056478211128596655845722863571924592750958432899889526294133024269425700868156469026911361066177582962259398671773350109755725408336057687622330332221065799811549817809226204791336495744905)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [51629113404242043478784088561919024339169985489643778394595376,2476109802076023411421133742130,275662981718212695444561971,27894846077250054004789,4090301392622498481252409876536,253908023169185270478725872963636600890,33797822254624552362046,276871759909884328860098623,295005647150023189973278785,37634727000954654072903,20284826335851861729320266833141841,3464767862090936524078204630721096255106262406997377504467126479265918,37634654943364911505535,213351479155282402505389974711704526980,362693684952237913229598854,304676020346983128644853896,307093871986212386994331786,247857539806734889492553868,3882326258719940343936451813518,37192960029470452228240,35422018535405181608082,2525680596383591735890014740637,51628770170142969698806488680105172978496383910597915816796318,11062509097488693951017125307846814380531064992,33945143977044304175265,304682366351142062699192483,34535439789602838388900,422939670965385880436945085529548917100848059853072063970202132645,37488323869908681138344,3297028587833335978,3549205980934086827,769322778442371270903822144025968141735908179459743916,4594082886394814637,3927605124642087086,37635645810052944601265,422939670205163319671373638410647456759675974562961757651183378612,422945898291716988916702551257394783125574123096609651263364440246,37340443892473248227511,27451944108493899014329,31436639006588096061628,51628377797402231398413284692545455990864937447642470643179709,37340461887071689810110,422943086003002003000171178707349428942816279026862658244459143361,422939670205163312729017793739200126165251986007872411847114399938,37634745028553745965251,3464757989264803248125348478693880236986501349800152041692272759447748,459410703171512495842435269,276876482798848542256013510,302264220284781502705279175,276871021877967608932835528,257532193801309606060925130,459410555597559907776635083,308311652477198167364378831,264782796915679820830974160,454574999820965605759787217,1267801733813949090692437680338,2931588307957733810748174934227,2169124850849731419436969730260,28383270460127782635296429072215960677383550231384029051803150208099197141,1109328479248702872074074792150,1267792054142494204109090365657,10304553583165017528449757380321498,10304553583165017636569135665094875,232515420514335831812091606131440415038427398168830826765624928396457939345628,3464772801216152624616643710838983421654316532227570070565802638352613,20608176124192823071773857920721126,28383108700452198909159087908577009432989215491685875525801107187435872487,15091123008167146522075523541246184,9087618921352024811390322480586985,19960169089388443691848181800870122,84415876746671973370733302711711670507,249923746626636680276808676727407649004,166172891338591740477356867314714222829,85080896432375420415290347995272290542,84416120135610186781315010644698669295,166172810535768285987940306368754327792,169496691514600756586147933799960256753,83085512698250258351621328679371317490,28383337896203787335876080303258516083927020678548812103985184882229027059,146232849007118906576016459992380612852,696981374102783355927101626057038639702261,15603949491956813944850474899610246327140733855889447181533567993057659785291656110326,305890702577699229794443511,3179183572322485750752964518136,691534197289090749127813928426111381807354,20203577843105996864890802501656831,2476109802076023411418449387776,37339633152170874708227,276871612173769171545465092,276871612173775768615231749,2773168248785530329362929557766,3723878398533908723924691362060,5709671416650406791040807536877792238129651982,422945496140238417122130724981675825096429543079334666303691858193,10385851610443466499399507460268310,5709682305020803908233921114056720738251120922,1881890118967272017599482241307,3179184782133857213492353769756,696982703574187846202461666431055875580190,307102578254860852318478623,28383135660400071263344049438998089384710354065027404854891085728387997986,461847149182795861154799908,696982703574088819461061451322748981092645,193451598099274489729491238,422940675399761215853760569266967179565843042103895024068654833959,307094609207254655270560040,37340497948865331536169,28383391799641272472309868214511246090610143913961544479577003726346690861,2476177510334213606610425717040,34536502762275232358705,2505892903733876423708277285170,1904769039061800980121102770283599451555229949952651704889584319780041233693712693,232515751690299296718894347528837212369175666834307767769548530654508009955640,28383391788121736136698058739786733355095004552903442549379018719036219706,1822466577016127052733388955963,51628598485742504792583683158646730259266652429876379881087292,2079954478262417324638456095037,475121129304775871720661310,308311653576219420471173440,1399410589795486789484453142734697555501379,37340209683300512244037,217629080951312053723341126,51629088914249694330912811485186338166755888393759240437932360,1125512651768782366572054186870165770483756160930455882,285340734711847580704874827,308308849382854663074554188,2436525943521749829174854394189,276871169560024181851693390,2505885649293406934004113482063,295005647258153567937765712,263573280728146656814145874,160191284663678515975019082395018633556,3464721782740194408182172182314991273389599419797904358522803119759703,17201464286141474253042658635293016,302259054493771569484636505,37634727007558166061402,25962752096817538851017276697387355,33650104048291151487324,3464738239794538255280216421017399531768309400585023196670707637723486,422939670205163316017619545084719389355198416566718683936267215199,16771401888260292465008200579203912894803911015,32322569069099636367720,2047307549851606683903408744211858228289898,23319278795876943831404,33059411971728812843375,31288920806856328880496,37487819466750415642994,22433835080338885353844,20528135976995314944658188500902264,290175255597014609049985401,20284846164660534773045739822358907,3179155757435102593695609921917,5709649626614249296138148410325377285687845247,3464721778320697893795805417707466206001947677251857706769677517365633,422939670205175293023938912471626688217642650017935011146332676482,232516303830007035544206561839233453751751129644580949002738731075074094571907,37486918810581583503750,270825949751560991858008456,23319422911065019687306,163512407106055497606972960848680133003,308312981777786339131892108,28383230039962274027360380529654899213715370357848163696476270175978824085,291385954105731089848115608,2416716485041508486718147174809,2971186667866800910915966476700,3464762924171193771733462209970352071354796053206872481458074112270749,227305653569578170133160350,28383337896203586493140484256301099488274251766959867054467109027275121056,3763566225299181200211601924513,304684285785520993186750882,305885241656822690489344419,299847992103141523242328484,275666523384999464892768678,483584496656866072398340519,301050276284162521898820013,232515751744219185633502926370387738937873710597265687912625306537980600885681,2416716485631804297076852040115,51628377803391830126743716459620986797140864895515470165483956,28383418766171966524705997322665391932544568015145727774486077613909778871,2525699947904541684425098731960,3842681952546502449131768652217,51629113404246429277188320727061881917538791738282541682303418,2525699947904559663630645043643,1747775316996684535754545089773759042527683,85080734133479678078673314406352658895,2079960525695456534581293457873,28383000842560560875747606063104855543080205301766414030867703984218808786,232516966316769909637057479978265951173029862252804703954253323102133726585308,3723878398533368230394339828189,3763492480380958365525756191198,305895130102515090966094304,10385851581424967093944713275089382,4278471909355921905637561999848,302264220266753909519622633,126291508056705177881599349423083987438,10385237520852339971038999866614256,159159039585780582870437593761799071476033647789692522424858314764371620270991116092154367]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 909741581506315764297732935224317576414388677111166276418074152398438761750708886476064007568823719235708666986701137036837612170426062688410914426957087484278146788360704632008129481970280449308679302346186985184586455538670745506727309411862822529371325250229029156413810122009642539507370290197151500610865080234438130815942871091782456874229488159829367504591456863747632183561070501369643387286558178325805240449541112294901384717595549700751193702872155162033365389443790668270629677336649692104051660126695228554229981009608404155733453613865894686827945518240015921759772179585694368525472671875992448587293942299613154640438111026338646960396510732016109002316396003952867874160265441689459469267527290406058096005717284714945471486988242058159313166206339130056282074711782422260441559475907626697966181612875405402239416312975856993048678010223183911066333600848819547678399744079778759814483518898844628755918230593845472721649980073987776922670692467082654622731494607198242343666131421392152665313764905632211388745395432360464954406503079269202613574138482183377807805405326426595104519890234762389417486282405449969846161232973898495654379591699450398773206629055661694237499307131624515538249219014829049018431676258668512419224887930859943492812116770998322085553173082191508982080318024670626409030356922237783594619332365288033634711064797801542684819747187118952188806740418592685345782161364883555279803957445676942717040680454694451843880580440884854673459250009807617399290305337704910723610558225124590686488661584883873753188992531940317096000040710213883888382423978502424848455716060486688719875551219593814187701038434788452516511124107885050644833461032751179595177941847712840043595641553431913355518963557613308243271200126779503449598379024609366280169050861850657158438402518763033032932339682079959512591976498272561017674418428927948448045600720200941542451476212217164116421859297566222911913677810039121008937579510466855061554614007879045266390290672311836678066635506623329036636490936047037395594317771980904684284941994621579059792524912584646787140376332874198541879816157493472789066107418902297638645133662255524372841616950466699111649573156027481463828822764967529799250334575386641203107207412328583524836307241057480522238855608161977568285408589214768543661275167559849513722723462206322210916248870657046444512685902490152586043387288132757135923418047448241846802208681972515891067009050989395438601262599345913048955945362456290707590474643563877311571494249975299130485361285608312393806706126149803677433726316161031243850347342504385206847043694599143282315102716903516906842631885538377843608660064607912527933773620413218438697744060333543911091091195648658136993684293700902965467737457944094049476418032544081243060815389465644661631234656211716534543472160682490807311078941769981376074592990279305120428525799681558979604097966588993726998799817855349022918718738601828064668507895629522690489554392872563918044413731612863179087719594018329210504949756342444916858675220541397017471417845586802703402909613477673105426070253389927564785573478648619046048556318150022800410290559048944714529327795039929666447670092636114747876269313712387167856722522429289464588357072516791884803041128404211469405649353109540083753137513263452988782490989289817465924755237537720411551741100610942239269134148548185572923508400193763394438752203717364886658728594417539637292651422294526524589097570229601304889681337194803899459128614555728370859261706037941065705408351788413789111325733554312639719472692734901431528194716225577581714381817934801335923943349874237803244573569443779739449)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3464769505385954034430694167522211661635413078647149909273733594653232,305885831952626452662231694,257528946850100063522169488,691534196964384000777236258740192720134801,295005499630151179220689644,93911471977828522495043130526227137804718181819117,3464762924171193846565635356764004582402027246351468729175971934282481,224883374315408254658487026,422945496802372276862977578845308451461043538101282006235549573876,422945496385533495958837768028175462441819979201187798539323089655,1747775317402283200554601264791981019767550,1904778991269632083676942406919862513460447342185397101712568075675027624347083526,3486193907448908450652113347336,17850382531872038398223483368841995,25962752060549764298607201159258892,301050571432061099081245454,222465965398034580274717455,301049538324314381729178384,295011698492852656839762705,284129004662733820374688530,3723878398533872686337485447957,3109815400085126236027799544598,4558194811560862488,1812555803146926324958976582426,3783299521305122741461758976796,2198811232685460106325825200926,33507749008363507558419750500410143,295010370147117773816505121,2198841455831238706829390717731,232513542888776141360034027733345949349536625076394931185438384432971836957478,3464771155711570783492544748206468490483931495549559158040559088870184,3723878398533530359980925166377,422945496532683000532915339209140777718688881789848690919891837738,3783299521305104727055732286252,232513542619161859924080350716986609218965776681401972251060800018373826192174,646734919404944565791378051697706857876088980772058781909751309103,659898955863514214128617805158165661915950867697127420816540181296,671417487764762656423702589436070442142378689290961755311019696945,651671433076908183917842959245382236082585858903358796950836388658,659898955863514214128617805158168988607499538231526696267579433779,640152901175659741622758174967480782547706707843923737907396125492,646734919404944565791378051697710184567637651306458057360790561589,673062992322083862465857558618624465955812754622196059723329053494,232513542619161859924080350718448289262260926300582359201269071839042367267639,3464721778320697842897181968693075777045617138064550393136938061439800,422939670205163310900534908287727678358402422233003546214780871481,232513542619161859924080350718448824545486552679259882144808942895653252703034,1531978879875396116377398222708159414103411773585536477570601923329586480010086871954821948222,232513542619161859924178457373654985447390082579214516482415153995897102345023,37340209683285479629634,2416720116099134412850043921219,295009779797226828402893636,165508845783010271029999256279255360326,1904750941136173956499271657316047118569484044310177573641980250963326062578312008,2436487257009934314915255264073,56377825827973983314762,249913038346299138246847887142071051083,3723877189607782855722345997132,28383135660394446759431953548775955795713371215719393031023775202715116365,51629088914249694330912811484050424193748252019596202435978063,2307666527567966671598116447056,1047160837581103830389904763606105378590316964113556445931142860853514359873489074490847830867,232513542619161859924080350716986609218961123328662096176682335096781213475669,308312980876996044913451863,28558900526089675608296524681814873,84415795567515961177601501204367516509,297423351251339651318588254,2139382853850607218198875579232,305894244658814946069291873,28383405259866943637003514793639909704632082122991678128479678449742816099,2466273990020326920764349260644,31732093114755835896677,162184315222353895374032518914072781670,5709655073123041011194576762293204539349115751,3464772798805843637950812553286672335181885699013395480271804379210600,25475914804108372118465889325884265,257528946742000473761555306,2337507670653596743769121792875,290176585582277483904115564,232516304045686613099820226766141925428323399672033540078934002645960781767536,37635645818847963882353,1881890116753464543982989550451,2525622567353521822651808228213,3297028567968916343,3179136414621700494063994938232,33059303885337755951995,257527913670236370182447996,696967412583883564673603673563082477544317,1881890118967272017603240436606,26043574675326189664545827891848063,304671740017608549830271872,3464772798604608487698159310894285249388116405731526627614166474859398,36749301304219057398669,3464771149885390413315160087380416148433016424881405275708555535885198,307089591692989752648967055,307089591692866605198648208,275657519914511885409756049,301050276284162521898296210,31436548934595548849044,232513542619161859924252035123299083228365102752627566349260563218603095106469,30992789678531565876379096182629286,256314706512447442462745511,270825949499359412725261224,252571494337902819915676777259990655914,4107749086650344366,422939670205163313825367089082382837051338769839339540767451685807,37487135018548069376945,33650104057087244510130,307094609675629017053275060,24015472387221949565587707439227829,6302358062110091571706661831930481706860774829376534782903,232515751838598752456189291039416802599713416278350886764258320913418641777596,31436548886215157982142,16771543448384361954536723694623727460388479935,10304702164983951516895837552583616,28383230039961269568453144568679858597081761465803045099497322222974182337,287131422228317885723299396899282101187,3783299521305122723869572932549,85858169183361952506212092313206094494686925803396147973134074407790595814652855864200244383086486479,3486222926243858164775181657043,696981373615767788967370575634326090687446,696982703574217560394166525173456816284635,257528799204034895367742434,297423793973223808626893795,232515420487362720304915288865688451700003478564528236014164336432388160922599,1350403942564537838235371818403174439134185,127825671862579503527065027598849674478738333825679772104147128318340301142559406318101482,1904750941136173956499472671730066455583845562382734629299638968143455685784314870,80426732188102589219900705862163670008,2436554964677522463775326413817,3464759634769311523485944851049158977217986201310860629838321004356602,140910500516138316243015288225541137403,2387036154918914045417848611836,37635303532075701675007]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 724843208019502730211973981191386504011444466220638166949640261232385190375878638916834954505084269299143047313799274022600630391990098542146030771652617253449363013517242280889462926842952897136899312800265585385803193359395836874339269873067589233958075041152809077124029779034115820883498517572520447759366520259812161083392700984728821896405277017308166337682590324208820955790648996892587195345932181186906863820953363611492474471360137723300135988219956810191147625481950209585899433324975175059366194463726697309845180881271463755819894194703011529191787366629499167105021630333050259551459761110499805602098831199935627030049152199436963198203721841162551180052747874013449110155171116606469170966012502832839234224436092913364076187783672835884260068365573513360745228747134051208059983052703496753730598463492297696679932715433216401639379451316330147583265708315257125279954314284266116682198366131814518329656250158914640346575286260120620367582062054873765573888015629408554965376207679349279419252991178672531501390254208124570375815588195885336999616286253428279249421249890604923099419460388995603082015478928200930847536002577553104734986111976173963465683134346195469281744839700893217677656781012606781635814084501924816464883224018274635605524597948413732621837339109128149939497763597002915093236812464294054437563162785729672370384221323053981681022580773746970252793936626076711366504659028922827587180605126974790475068600199330973832699581517918733300462587337566685581716755420224895603871391951007718099307863619719464215029175104322725010909415428689285368304293539777761613714609959895941664393300898416045928548694111363831264483300045089877576714205787855714254912566005039351330441761395374453507168865449950249756042233617928399914294958668682993307225096168236581200961971585137256340273382636501599482140894985818827396109057057250926261974278821617410115562725689781026492570807701943484197632476658226559948516863883890262980306202776079565639808764861268288787071879076344190400136047092749588124430084937081093719768849543238751277580022777956723174948631942703439693302649703760206848304261947590200992783532526276891147392328509632152419267493210121653897729086102540249064228295816565040899838640822469853796508270645617508698255620150563197739149166840703078720845174137551235301983341632414337978384599717250745623555940015269769166340373038206226053616216955202190840828412360303708099847366039818636085447953900866476397932761689409883959343628743613598973493907542636047875730648609207243856155720331612463559436052324069654679213464297799983078433867941579792236486782990721604878478257863308729138298573334709952307163161412449273549999878036170882276207642962388655147138537606498774498133164859857671253416701135905815809096187663298578184187242426902439890623212326806227166997691724370519117272420426463425530202354614837550802576670725445855374949287971764975437157830540079291865703409388448542773729870304353562784073718172248048152556318744110619748325855159643903873476703070800298530084302431172107801056496313946667497428439305880346754506579248477652387675483326631690066247319821494070304686957389255176933058671156856983859840813418549567208463871605028705911427719237788462635519630150440041129513673491434590228523477821183722833639961155221925587306692791781528810097671016701482110134887914799428)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [31436512846421143692288,696981374021465522821229679394197735482370,51629088965133334578000190734188471014968500524391512700920835,37340155633507915408388,37339507038180726318085,31436620998791220077574,34831578539479455081479,151133585719689195734475784,264782354121709476276446217,305890997725591199973975050,305890112173789270858408971,259946208121448173377922060,422939670744652637717550315223997958177425618059881603084504572941,422945496262933842093590591174187239003389049002568523995392812046,422944692891991436348344159760566251630350169244511559439202165775,461828407164722774384026640,285340291827831633759872017,1257880076069948437562737533971,28383230043253885621151780591705554718941811014884606264479918931855057940,3464734948785668812152843285557086517909084749623661729902579546366997,1257893373811242338514801828886,3464738239794930574138677910028500610265598357064302066756178383512599,28383270470007238369005657657328761275534139007941806179675520745407292440,2505875973606628843156866245657,3464772798604976382410399974593500420224085905388810723250255758140442,10385802025136883935279261779665947,10304672454427731124352693495112732,3464762924171316467160992100643049642806648510080348347549278453146653,20203696703488673520364641367893022,28383000808003156729013714687132154445673965250080822287192667858493809695,9817716331555491848114816317957152,140908553385004486398664453036908520482,84416120105873029470470410794578519075,85080896432375420562882314982115386404,257528356446190115056690213,84415795567515961472821514555293180966,3464721778320697842898643871749250812544457717454679732495413898585129,680645826567266807663659079811692598666282,658855790409771905004532527396740156859435,232513542619161859924080350715159687570807098431096253794624833059346131919918,51629064412279971302720973350887152811837160195109105091519536,3464749759331266251802321178647773238204064157649326283776106473759794,3464762922363118752729464005936222102919718973082627611843960606336052,3464721778320697842899374801022896456608387914890079723901990533604406,2466237717670549623838492697656,3763488853160777663870545044537,1372184677047283867656652486919145144263738,221259253493999756571616315,2545513032424336043826134099004,307093723817714255209833533,76734430544409790058003468433990717315016251138179983305024575,301058835699517911549027392,286550102550648480237823041,2476177510334555939558418129986,308312391463996776758846531,270821816563995774673003588,32321956572955123754057,3179097725453571856390997419083,28383135660396857387261519597234930425614619578122527072463204934961374286,2505855422015269322861316973651,17769500489930573759258854502376533,1285060426521840917223159052494453521687643,127826400674707558656639737795043557767082988026468137313613272974343057331870400486089823,303474179122051077823407200,51628696565457486120146846879117429974111910059416687853479009,307100955878227854523049059,276871759909884330202276964,295005647204103772118819942,307089591692989750500959335,232515420392997970456068921489300144963464096547469258126299544396737063199850,166173459780896683451999504693614683243,24502408619624691962260516243973231,295005499630151179220853873,295005499630151179220657268,2416680216823981986503558210677,33797804220431612355703,15603905025986841601032587756812561225088222986137932129331929835713900706907389469816,2525699947904505627032187020409,15416493386689754300513593473180796,24339485793635942417332289520444541,301049538378357577257624702,86238945395240202746461570125643038035841040655487,1904776274189779725804372058491196293238776396143374005216809118313520961441539203,166168672528053819742415013560416150661,2525695110135119783458046682246,2386991415660262021921964729482,165507384894864844945265952432606913677,2545513033014703918377827083406,290164629966060217620014223,305894243776030252389770385,24339961177118580614634365438305429,422939670205163312729017793741193805790702919878164760716177319067,37634672962157171811485,1257893371597633049669655635102,28383405259861118290412692809376496090270747747268315995051927821115237536,222469359995293901565764769,1904766324411659961560166996602512247166431710397784998264883307540113980489245860,2525627403647438611418224436389,270830672514492581113636007,308303683483742931675686058,31288920815652421903531,3464772799810228976427558358295450761511576035840133314503153231897774,1904750941136173959796306961308833440329580670950207792348317099590457166163911856,27451890065298370503857,25475964284228668315058909844972722,37339579102378276299956,304684726615631593969067189,304675871025422751275328694,493710830157302621888780393824128642637798659327134018845302465728,2416744297419774144186211935425,2386991415808124235677608486082,35050153013779239747428864910697667,2139382854588404916955612619972,1531978879875396116377398222708159414054371917373998901707986461450564314304031969782156960966,187009140609789564987475368982929615961460354093566029006187134346264447357126934010209480,3723878398533872699523302991049,422943086052041860309039288147729885538255180356217098439128032459,2476171464524974373866021659852,302259497341767516307956941,11374741344233143026665970424520516869722547408,3464769507796679955682881679697580372579701494765174213839833456223442,84416119897888222538150001747999335637,20528274684314352480884928457843927,301049243176385011509765337,20852803126980523401078909984089308,1350403942564537838235371818387785034736861,168167626293144642125350187736642233566,297423793991242609478182111,3723878398533656513543022617824,28383230043251273562108331170233823120254585914841405230901244662031623395,31583672463447324009700,2436495720228595432262971630821,1047163324197285873893704870942390675598732759045605387923689489580445231477539792156745835758,696981373615817341632513648589788972852463,1361292982525184873510027553890273642751216,2456354751309061566943063713012,736385646435851453441022134830014390995975022058185973,425574947808184233476793590,270826835195344703128052984,1339477687708929922118978137682629318714619,31731822944967077963005,80426732188102588777034717509211432190,379619974628471217819821311,1047163324440134315857146438546405416192586018337216912383146096399313231356261444824247608644,6179704542042945228142046050045672813266386789544185963886,1742394607262410518940951952488921359197554,422945897874749479311804087188110600324794274357745445815905986002,35130401162713955124689696455665107,5709557067813683773750473736338643430239380960,422945898291684050687097894364307441238749354959227394668004419071]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 33017825761775286358789310035712218101725783844344837599147911037171412006873441591675231238784079628010047305438998832398935315858968554421826277313386842122155536165294816354822199201432770457700759799567906378275192534722744975177216180330545562547273179865607451408448978709798427547097031075013191283345564509122376777603859999255504219621975794464854779279293416412205915132548506237881777334064077780543287483399894293714610396238327225268963996885518347115268944192571892732945376834201261280716864197139190554197051362872278210578653753097061805823372690907548765433369556914250154416735554677555363981189230352003338994801026490636622522967888568853000760673406351345170368869238021472808288234537901256142224546292832764946682782475663647631801836058564390820312293494144374142277807645124754425122013701217275063158708168309215470381030475317420893859547809479227566307508529335061257041732889881049717708418332734651742124904411459920159216095153696704040015072854586927477746496936924951754939418204353414204148053123883025896026463704143035461988768055104469285480102028024344169579324291965834103839070265866139563084071037326618461645072170657866604933694134784157314033415087806112418302516005955417618885197316046559732254970805519393054331497753220106322889202436097387223378377500696456439248925373610972398407512348145172588259945187656344271321094844835940404737447029292368314855935991105353544702926615831086391067318782029678226014177235012459017710657752754539298895114902026584369341669525998952016073515004027224418613291493678446517060150531300660544258687386779823099374417634217530200307015273359378374549137431222669105883260170675954743064229774905539594832437289974786056174436296025557426595900954156820335919012929331695563111565270026105267050948178145558428696926450026621539876076411863376946283100050848622656155161291288135546979301010992950012800814021077269522268492534215494223478614254464151129383226435021691672093130068177483224128868845755593955362361218826791471617767997381744543067100540020730834925389384289424852136894749667224398349567823654630018469666620837971960373777184816286812461371011167720014087589735543479898025471943960736066841343844705526343242506247209223934070215371547728223665852131490890449092085281006533630466264699829054704065000508323703644309290158341882882659086435494169173091490726781795533130004769275891168854487339685320588496415790937903924443411569747289648503985435280387341724968736956508533848401276389116364225217962250603539416891794367228332507506394694422022956306817185915427880738300015215742394781894411015022702395639200640771743257593499675208014745239906048596681888690268239110504780505198083912943417770092465034352865772429949582091831359075669277556534661838903660519143043135818923323210334217930093061042753741111171026199539845113412142110589084544567849823805475420396104148768132954039295850337844484663887101993868876099764930133024099532700556935672579543114540184701541834485945600065372682544132006336332147720235281105760283279324040544267490359518493174990955906302708787931591505455306973772585094630489112867393893979877739454311276603931165961496573095940626528707426071280291993334411181832783381968303303443072419004867694897102522265527279981942910294086788808827310102591373255035260257971494526966683750339412093719702119513533642245033170925085694359344117661329745211338700865269742349084691954)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [3464772797399405032331802018406841419071016639860646240116955971626501,3464772795389947746495650666215485578186989887010710068857784337999369,51629137924163754798804209861180830506125172743378854747612693,159522045593019667945372442063025907223,18499399764442365143644399300027932,232515751838587233321686270010766476299197983153194454910298767448924279318050,232513542619161859924080350715159687570807098187638005445533593419836742116902,1372170053591287854978164424986001782646314,152214456206952561939174475619861997257,81853548219276096073842686048561171675351149225676,85080734143383199721626390246577940175,232515420514334187111003256171252080278955513075796421497933441136806738568988,28383418767814457827994929757786825142864251429014096152426711974185051955,2047347418577496177410013833326671870895925,107458571992911574750470647111917219179317169957006343310583335825338422802488483841583095523169216313,232516635032899184138754032777288097160278277952041459426629308744184676788055,14419444471346018452282773914867184933183299752997865400673861072619732512786914504642986114230116,186110094013833078342154258689424598889,14052097625589715238401640030093568131888244251694512452851643320825859515475392943070109331826542,28383000808003759968406225017588604993016225992886358535545844688697468798,232516966545936034107707714311446210218312957846411410060131307423821171304447]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 6198628970076293428912340030617321172289447636106032088888132535734861877236879662204241001506337488024108402311574854085383574912196924024983518280603399046321627271068335277514500236154159700361303866844712013732177051087617708442661826541812479106182766818807840761981530338750602871929234712159626088101462277258584021768856699520032677337002713825772404196391740448047032038826232094122161352573020978386014016656322447046856891232743567058388176710582169368047700018834462636810626088258478645906545903490618555307678928141043115489550546790521911748780958937600596361488469536306199677290967342395286211279144836103749979057261449126212180371498286017565393572459276102158275195684789087670873726351479916099016225137409447100709135332035422084949257607110400211401029643396528337478451712578881978617979372473761009377697713929082791201702745238371609090713066081322937011368659177261102083455560708767334136518978500722786903583823173466425754902853466366993775701964530645065052281972369416414758784065062425353686927308734131489984624222022015885883371255482380765508226397619126177503180861515951592913239240916277003511632228803239673232749429643597651042957201883310487929505124324404120232072574270626734989939395250879173456609421532710877770682535180207992249227045089816907656504440037805367844737197753173242878455437551399802780788392493641281119622244393687758023157167482443423041912648814283455228766580060885976059404130650156384425149918746821784643626609513683900848213517875958060391259776897581326999106820728962888617731815646489494638767721697648358925217535434618137737103172324804385072505436363716640441485016190651810052624313937555087092059464853492502754315042000640027937294370153204454672511454762669047920454252166476422492360856686720488704051244534484725602659345949333811211816958547737831349857785417682853426773029847728313067505090443002213973160225213391362078069109947046271420600559684756121501857334137370513077884786573952102172615876391745336683302368660042747198504941212428235468914068749987044683246204121712505102452625952493068154107066653561747523403090653554684075521914819908390142931834466953644766830110483683718746573258416309378609678560924977548419822074314618093129241035439241557008609158974325115479530030585176987667848980237445327921711739497990596360001284646996246528573638589006106978633556274564347005654638995965381369553078505423561955810222705009848010608296253119208939674830505164684381909590701467733782731254966078632794659626213796947531269151640900328472249127974378037507153075127081960022794549943284570743898053228911095831351323956019764582166897509483491080551562949232521311263449772610180278022007712837690033401015465258919749550131956842515211388878047889294276148887051471277060702101332976288237380897293396132317521287584951068962708319352295572925159850208694388154378)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [214866466393262422863882391376304401951779421463549698532725036508310260341427517291440180,276871612317917347922946116,2476164204180808097878546819141,1350402616338675437877422097699664854394969,422945898291684050687097894364307522408001850823041259253781539017,3723878398533656460770491017447,10385831803403870842890248682514667,308310325320554328553400735,18499776098214308457709715590523296,28383418767814457288529559147580685419973744061389342035172159359951350271]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 26633931215586734356392303219053780666464914913672873665559787186842633628788986728596125209778540267377294063837442130800212676846029348418260143887615589220335785762291164358136117472272162956683541989262893494748528978844033524351377637399955332210933337132839388439165134678654546139132935378766949834914313776083510088949051045205768510827775124723284263028899328951600382873039292444889269429870519551947959114623901612762838880808248454501785466954581256125390323930183326935925582585565943798781173329850441663106882426966882400202413826594531844024522903121557649078709067896368357105401910490673462422207159822176198669210500122641519371154313372608259527591639182756706666689438764082551700486747629056825306158485680877603352817785212384197034541228863116495088495960942223818131817765985156123760302738674499975628998520119291439104341010343758223827741256189097997642949713125230442570666427822189353430202318681175727979497188664880825952578877905033648482630862454147357504995455969191555245398730450312549574928719976150001273015391247854678129528294324870030975376987103475620444014900264197579437569286389150512083540754816050656905321161477404359459580013844953625350244714888659015982024325317303162567723138817862176385991668314755408251092058658225302394692463943663313065325647107213335650910705538046219613217573618073010284416698612052409777036495758616006737196932033555774587376317082059352046710514445956509955025221162531076680307208376852050545869855785026908379060843387928164619403216105926460659224541913029185589738143985926215951077622060309159811269520533217076951462519029168772759049797589562218298998599177102418108474414723916097947022631463110556232381744507526922114593162848355233869967011974330835857347393289534936499905078652590266270097161157275829416504808323895555756137375328694675466185301278222429635242632443756853040002774932557153926779894617008557388438955660974247497542374562000957036513926145391277146225225952265272106706834174882350526314213599122225785215489864648561064171474384598145703811626222525063954212284273177720589297212751297387439815932407065713477633884902740810442166474068642796132044324768625631574227356407131085390058905437854379448086346350312160276222262492865098757100799002531359478767810349583284549789444390408494230093048813440474595303818354410849879178324770527396026092752834994944768013013924214704291619749615957195685463535191536313815355564545810886259879439458492606305673949664324635131427257681885497288992265494773824644009931879871863267191329750209186638616995523961553201410920347463172382466402441858082505613781930577169889342810982476245617325478646538735572218532029200147095606913227026122591903406759223983830226492290370666975229085811868159630064673307035272119535966260169480)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [20690553701682943596173550993975812,51629137975059088218639879683142998159402565629099553020226126,232516966694238786479185197614282395179148790951191700017951028677973896374879,28383337896203586345987979951317174091051563317179337231507866624611101283,19797969280834093634738913020619365,422945897874749479311804087184122916050237437624825800858468133591,1125541151407288086874043367314082631021644074420349878,159519692397690298033558160666728606676,422945897874812338862690334309895756954751735476855320809139645431,70273941137865055217004118408864668914542698200151476687811843063383816501242351684835442801029458943]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 442355659123917304836512327996559097256271385431250835441538794904776409441366523342311041610254871763141286029394252181619606016811976971480899507011909026168356454346022720413749306961296564236727251661659966459420075062848872375547524684665341420904117505208844302670217529300623945842347618308683952224739939867093521813998047489256451590040908172449680511242249737346580596079250703045202058224153244711763611177607893619951115021566304309633127463926406232621605185159898420526567539502334877433177118183491706146783280502176158432306383167914770241348283396378050726700618452574058906951317631405730988548067028374225021518048304771336866319545421289231144183952321796014218605455007170813072583534995621282731599977714519415117904122638904894757212115161362628792178710544157261913179924684672155765613226727613750195069994265933929438444539890593051957340660191985540692511271917405428065134118190512662277725924699931270928436562075951924300063604941757565097037799748058364461763600608654217278000948012059758315201433010456495600092293348196531439158247881559645763786163361718362810685114517196509956041530594103662750044381551865185991348415728276706370703362939821351790732780318976024124931175839713264134462777908702349211365315256628632239697564101058708085547262514012239711061800377769783451730933900252407025967979573100297197064581204228950267451587818349779504412891015718254384500556297978989380316887759521353960471243356134908649587462171582200886863317901134932762475923303375229945535503155053058261405383232083982405819957589926234233878098142961977427988618548369990612218830927322757368515015891862205644880665027900325637339124041151548041612237494270621304732259595298942255008528483306575482325762948217596512452964254757430952067666647383158754043017252082717885399764385301675864514402267741573105536675478384427358434164142789532430316436930362364906131908720440813100534945446647449644187085939786644834022171909495744746690735309366958492932736991851108762964288459498129891555115198746434368868131903854055361298666336499902775772758568900318667400349066277931425324353564518205692216696547879159082614618951402455302725711113701556369175405861098212982594178282755107139470457150582071704951533184499171234162006395829946112239011745226920057573924728914953991182600303878440899132580795907926097746601148621823256448635259572609161388455052191248018077830187882570235088798546765226677026655614643865094742030053190465355138124982065518725386407172370722978645581897287046878753723068560530507650280933880298066537669896766483676695154648821766737708806250641645195116565578917528037229573115181584024476741631772510388692968892608132847316264137749084300433797593498998344865467783547624218877915090480996819013878339755191850458110581469980597116019299393304594719823269790323326280792572317580017217610533)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [51629137924163754798804209861180543304036058535155078150794281,19229834001948184766542715505781890,151545135966977138335905973701822426243,1742394607262410528612357950948604772887699,6302385000508270849463404524069886911936993054140933647551,232516966316774846552463963640606758350981939813228139519039949319772573052108,276871612317904150830623949,422945897874749480773394856715758084924537446389726532916160539856,19554303001731214255016497054395601,2357267558304716979222925651155,422943086052041860309039288147729155371509448896081836338081737942,422945898291699028156278707543411042509585740802593601237464427931,92084595040053257501194129356941414293557877190078,256315592190391944733568447,1904778989944469811981646860743635137582537506575705461212794366427027559995977207,93912854890849431853916505711627373577060963495423]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1824106334160796642502492571004381499749423612890861308853499240772316211395674082349470256603067694230843007803086370624344258277001476495393325075611596696104369726666627121102261451966537119128832730728072158098087260125870989826510133570235577344801044892987768518562257691669773198853308092994930572907297555914159776805832579516898827373598931171071631642316229590558575096061555473824825608116746156456919733447557866088217053079904073351171148615891622545177293268984526775804658312457273813382333972885804493599175820534658298099194446478388868609548800189199300725579456709877340800532780315883627098358522432960636916115569322181942702494194562896933659577952981497429393191061838122172256563746992491451937186444472287864228835748619604602328620934693217946519847720488869912223003341097536728268232607640338869948924747995083068655483767764621928063583530136339158296561554546941273283239336841232280887738265181189621223950309198130707504442094764996976664258502878722857568849585327782552276154837071632498732847595194266953189742439160360847101139593889654850517194266819410960413660113689478572674234792270560482469239856450770656660073202039359547789893996392364310807536713390282627276624210785407969433696646576165250183789634835270272380984984644169378004463283099648129651676162767287680194896840968867737717337629461466284015263960162302093007766343117840768946377509020761235610974822053566787872970374795835007594708503135412231347063012086473066613658765264873890895571724089703003583662323505133268727400458126536242889313602200822817748703152215840524270585609028855703785687040525797064470854369598056916213731705497350302937511607714458019781446818423903216306026061214567231431611794001897981072774397852479022244228848870359106498612416603869295135636866093966774089748227779153374584990066768776303772166332163025395169241095277929483048351382251416788760111594628129989143253365649552986689840751287854449512565180750305960771853360574879042169849778541479001993429819759448485857964797612219211869550694291293774819410244472997243660747179240948758491118644925500980535559362248746939249431372327875138826931155314515573882180255786556708445593724392920112557084686774071634024046240682138532273512010826025272483778873726836165297565381991163508670313023819341371677287880565991745914649913083769779440862000690808860930099155333219262020473322115055059917243011057348773466217337670252004144489068762141019609191680405718853124554620172437300014043903230361229310436301485652920432185678143896740156362779830963945593509881373564970502364719727881963030529658753493612411085730473407856081550317919335106734687750672812757353841913498991026112892874838746822446633173542676484984877936109967179393259885828382733826047560490024791036756289162512630697715630833084538389281755659549680693867358754970)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [32026880723170248699438,163512407106055497607063043837954633265,10973240797101630572086985925557503430237105714,34535710009978527067799,2476177509301538271429878001429,3464757989264803248125348478693880237716668095531612176954373805747990,51629137975060916522983240666920273424532628540826926823288703,3464772795390462679964620809436199008047504091081268524201176829570947,232516966545949204572457926366720133666899331823854654229623220782335641563074,3464772798805475743230167541483619255598134537298340632200922428387294,70273941133789988132091343039146251689968184708188532497539874545352522584454327766877039611719495665,15603949482909894297697711261637179565908483164108635141573535581898846336144997920767]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 47631158408296280318947318994986522146436393076342311830680969877102392659981737245324619126205232713501867906946479307967255412496381952971837145803844607300027150191082967323617792657417807571070508386733324710766054667863833139856466507737335472961447385019149958148518148616892637554795426301714789271350073108840395138632711014057644665390141628151033344240461211046241906572348872823537471307336443509023493859735170575326054215004736303712256174703615812830174288645148305316935309090561492126079745144328857034229744181104139342133880247956549992614207513061843110800282563044916291271667931866006138716399005559365218551676656405630797628968616921151533118050997736383375776350111428997622582370824143534025333111737507565301155602108880558491712798307264242572890857487033374466500117198452809008793097522271905138875507847571090929164237440601599441900393567805296194533807913885321532372168480725597513255012970159404456048895158273581405916560290562986238803080529429068597480065456182196808908161379969115853349394552210694889606970341079122735255679917632691530797552311608953571289135963056154537255225551258477710378666040279326480774002656977767104775407907701180921649435487127802799820567742160888109145049257843188743762119177675374900441741311328774697110827827869736288921671366715858256583166434219980198586230406924201555380829647576669807777966639479312623189274867971262743492536323223767499528429108789842218141021309244920188060284846853932092333231537341079821726636781075573315092446372606354052978616864028760420547814832434278292077535087472791476264018416381285778834447648245951131932986926849284805190895829175688787147169600171247732109858192251902471844341571096551008824829210816590702424330881587046978885457253221916325285274296587672214910223062386006499889624470128651848043343895478541834944073576584559862801806030805875229718588182779226689734816315846411614801318847932104447599840738472660319075909097286074259118780945283975267376076969019828834435288996393387284850224756212991384043465303914264641077505723398135663041167156719929761158354199105370952919830020332506130278898882098477291384433596655998580651972804960860667726770090511561799579345077963105468128498353938422061333034095963342841852310219391677233019582942946240389082420563271609191994498098095295895334600420472015140994926451706866292804273203743751598401369175325176311952936796767776540105115334570111563482567994599449503939942746094156387011010845163046820595261247175247329317282368832682476551727956327997372096556547259870697905602306179415817489233766997021465875564088916605087357447389940024976445109459309590323976564716307913371507548883005103548310001152418075180770851908767700156407581299962575498481377169684748365502489436995553614956704911406320325800341311547393631836791025096324068256815141)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [51629137975059088218661659083853934005980094507782246466105589,20446927153929782092425736781869304,422945898291725966554457990746001157680467488678209206744209731869,25679291031035611230494,51629137975064204901667235198486231715406240177621152671510819,51629137975059089601335086641211272535420296641755633895649572,19797890041791246993900453969015077,305889668929454577869041958,23071097846121668891125109616151968245694798438017407454858844119022784405494123770155,28383000808003156729025690597370004234435197407519584169564022586926739757,422944090486405224931229551793335380379688746861153103167058391342,3464749759331266245811260011950688311212809148806210467895710097649968,696982703249649497591336151901919766655281,279289906697023172663292211,3464738239794538255280216421017396208698319938295340937153056936866100,15416493386690197022371360354742586,3723878399419406447471489757499,36749283285416058597693,227305653569562776970375486,25962752060549764190501018893529407,308303831273901293109588289,25962752096822261307552350365069635,8578337507392449916980860421848301308397705629607036766361023955216266071636630885982325345399113,3109856503562993133414639055179,253901431413351854534930765,213351479115628419907358341865291985233,691536856232048340511687632346929394364754,2047347425798103360846760532830050444980563,1399389981893169627501668794509896597680471,37339579100173347762521,15603719709787537051643680126812701407697614458680824401190232230664566604822026072426,15603719709787537051638742407618373674676516170561421394929657057959500713241631469948,3464771149885390413316256927243152373286037315685112475749321517871486,383170293290847659277059396910801041054619024484413838,422945496140238417122130719535826779214693179974944272602224701839,1355848463355920025909220346250006740283794,305892915628477941418537363,28383000808003156778161331069214895576897364506707011056419457030648279454,10304702164988673973479291074097567,84415795567515961472821507958223417760,2337507670653596796545680421283,85080734143383199721572292067951686052,2416735833167969238120587768230,28383418766168952731223321074845984762322835904880225208324162359041241519,379621450331966111025312179,422945496140238416025826074683038893714686747782164480235637354932,2525623776427347999349089087926,257528799168047884085932471,196746190303224765349458874074523283897,422939670205163312729017793734547665811778340513645725414775304636,51628794645162600839569233269741516965598027974630988920893896,1904777181687061772334329550934875820953621978545159423692635456491649711955227087,1904777180693021559022758502197071921152772065193161029314397882695530060208910847]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 4518070099039802858132651345323758681623731684296692880150355465495194860303149950237942968214626562374079108014812405948603239042802883997719387402975378944116761006745903666799161125723352866219402104884058668925872121529198948888851389762993127965334672928725204254754855902083089901238226502933269510404376491780695936086581557549495839577548984612232140455052464666517408751413026568431689290411486768114892040973299631606027647078884087376579362019745411828995662125459730392276537785823670233247269740805229222826006910531363459264124506048438854004371572879948677193668416368954728729310410537213182558284136665314245662241543709772572773901263935078126116455115245740849966247108503784813938034638948262957139496580583139617514199522277230138072943455779579313854427341499404414387827201360847803890730102188883309824490876721587377033253971256336445593166523207890744429141981594271288191167812748251191149638576389492033057602378497905469511538160934362074106770895360461212620779596159983768199886966078537436916727986243735187036660632099862423823547644644709734481320495961362597506982873421165332029256695684199832552060656405510425039827155048341705088437932410836068854860449451444705840758770819296561239292669004904639042614319494149864613925562351717013573908888073361680380711176518800984270162839419004593236372089758312537046998045126053692059396655170963507587371154756524922940962841896591263458287403272818842517338885066494535680197580655847888752795625605422084314918794681267946605399787870393587619849120681322427768259118585811949001211914998225156804122237086005427920330617169732723794457392192176211952121239042361282950703798494736721154790692786079588840987105278276633946403793141057493828753971869772782738573045064414681960361405369750331498788411190208522679972708961889034616531002918691056045812757708023392448607868907395911556207443014928580002312471150512456248591269050837381233296858378636590215063266921883371758223455639001264127481030298372679359669033303813088276471822451314101087078812053582275677920660640274598527271472265044481945088977689182838541470195102971337773774177561991666260988758174641338641779844445666099234251867829904168490486081968763906038501928193767801726832793345095078994314442076552348760028857018807712759103954363352926247774962955877047540509558915954156735017227983595871955480452068918161590424541160653725604309834259934643649817876814799719553861009178590940637852270697124442422344446187312779916726115131535100391598031484127595972752012132587754508160839157104086268103627461559289824170695214800361524906083011115505875330406008054913338573162753993953535425451398454571437680189070365824031365338535669325504018823958134134915155710882702817073888542183904807970911649682301793923246457536588997781214638738056273027409773133166257800628739285807727514136120071660545229716001717240826505541193471200097576976268492075428002834076438438)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1290435816098342059618148597386228392047201,93911471977828522495043130526227137804718181692196,85080734083956028926662957472991425317,37634745028553745445670,46773449806549502104435078530350984275945426694951,232513542619161859924252035123299083228365102752627566349260545195406076621608,212686865177167964631703080961911337769,3723874771756197669655498502955,93911471977828522495043130528293407343548512383918,33650104151658129175471,275659882268902548737274800,34535439787401395221425,30107680711777067643826,28383000808003156729013714687132154445674533286303951690803320314742846387,166172485690399667443894345171471872948,166172891338591740477356867312026039221,645089414847623359749223082515152509504487175166669715185943753654,653316937634229389959997928427939262029400854494837614502686798775,80554071760682887466872290668721394276849471154434499611341752,82161009804941877742414252761062556879371674148217292446643129,28383000808003156729013714687310582185334585730051557519686165995976799162,28383000808003156729013714687310647527525213950104966082129997912067060667,34535601934582582522812,422939670205163310900713363250640968328180873712729459533131592637,28383000808003156729025690597369993340745859689845522031544818603014796222,78746266460891523406887583314837982530932912347834830548153279,160191284663678515975019053803954942912,15603808676111762531328092992559028047739622561822065093705925975387226046349211644865,34978161645170424460226,28383000808003156729013714687533676765557371096286643421723872502777951171,165507384894864844945265943636241462212,15416493386690197022331776322155461,10973240797101630572086985925539460442811184070,1355848463355920025909220346241205811983303,27451890063097732707272,304684285785520993182593993,3169277630613869799247730160587,275668146175924032565720013,20852832871399801743476239965893582,1399409925262618514887761053476207931864015,422939670205178287641329124823639756951590307472477590907136553949,11329796807334431637693347068752662325607314402,2466273990020272877568820818915,696969406425897053925368457537443566367717,19797454239743702809986264134235111,1267794471994133433367439782889,305893801918962566251754475,3109777922941762106782305301484,15603942059547889290996477469772822431282821528186200241417797092560729268603053192191]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 25754435373408462691503561488032338965418828189459482594387796907032468659791799924477584585667525261379769377636803403906323272261619247113819813881841995240457858722356812497125162403769181538516674714577690137223400354681647736767829195875539000333972971627850477075294711194429238853680204049441586116396107306693786110722439326927623467600189062269388362001296431509435109388278721995917410392232086674271374307616578841456226512579814250023164019523306033684563031000962009409281814797784791170318120999205579650281010405273470765219648199912914993291764682514130516461230966426037486502721949071685110749908974382080235074001081389130793373542886141052051084268559767139384534184283556604380212957986510900658018863306299958267996487908048324437423738254481572887825478494428807890307331094574648599065416549526432972690872425464930704576808180718780186000647073433728536916242489663970510618219143203336972664068568116101109945993396321855822255308703835127496201174029317532708002454128925309629371781467464420154315511774396792703156662561146988158647381343535225157566822557340866834846507592130751799205994971073553990863768745712571960191500494627051640946484754972484682489708633986968448339968340454356070842712778794420988859880049230336437600812970868136860074229485001914268499028868650535064350271268893775835595167697432222630365576494133029801056824950570979815684958404705762759317073467134003715029226349068904530481817658214135833831088732300393038447461536819518195041620717404348547977265120151715119694700709301951258915394761235471626067510556104450119173349875286110819355634684952295580308279181813423683796062309885604599872777427022716064068331761779075849981461411682222695726285642730669816858713020632178086267209525926328087460240899231402860528275402817312253505453703098617432847523061195568646935245057250665082065273943392210569868217022027218535400337041498096462991183573000457143011688890781053223084603430023813339417242912817848530713617256237766804789489273126138014353592712269095750357718578583014421665962749650822141979028231303929990563994689630506710694628840113089480861931145305325064824343896342522534837561591715585382184488908155827009885403847800793255618362711127427949475923041089822296072168556250013174605169884158823443802931013268016994293718901343014467813240234385150254213771809373393272077435585728321048486290318764286509771515659273141906777869056930309987516258680097878413564567699373268585982283894617512039966266299278693839715146040740949928869593380843587998699035929248028000823114373476798806473605161808184128609876870282886795086725376133285431987565522239784529131559152717075190724488630875831987249456892836592962846738303200062665451294840989560821959542413479770021083973072035807399432145087346706821547415176773731129219081554401220860993388720256823320775686586536402711945541274891818178478444783548686820734355031009538251499767224459211258044624216601222863248596819860841650070274371525456026322734152)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [51629113404235100944582464164251648088228466340366823055471635,20528215254728510756178784722498583,3464721778320697842897181968644061821494907380703866536679837802837018,28383000808003156729013714687310582184004465179489853816336817139818312731,78746266460891523406887583314837952820371084054992694910694428,79750602738553392329101309622551179446947460926106940432757789,81960142549409503957971507499520317644333040748995952757748768,80554071760682887466872290668721800367126113129436009026860065,78143664694294402053559347530210056463342808638761819773908002,78947133716423897191330328576380637764603910135653216191558691,194973537611273941077618611284656175797190021284513550756429652736461147351860507961078821,3464721778320697842897181968665842551758357565855695045952747549635622,3464721778320697842897181968665850528262355216100230556278513707824167,51628377710591224475184736724931758813407163379729381482345512,22828264234593452757260176877799025388112839662813193761864330782910586095106774053930,3464721778320697842898643871749266765227766075419710381271394058286123,6302292200999905331444778535238407075998129247666475709485,9612581355089297290879831947612058414420287311065501709358,28383000808003156729031676908076511600158870860645547359631165531138339888,3464721778320697842897181968693075777045577519147589982509624590644273,22828264234593452757260176877799025387382088860481961096942215779474352352934510244915,2786653348949396088532736435278201341054742844306916430677477824393714733231158325,232513542619161859924252035123299083228365102590328670602496511403751417820216,232513542619161859924178457373654450028039545325563775422161386317150788826170,28383000808003156729034672256083640148431745289400251972934075850284839996,2416734624242149630103517410366,20609216092972056582804497630213184,422945295272982882190450660923752204171855109881805714909714953284,34535439787402737398853,249913362270612562563849539568848876615,9817686620994548998988218738979912,232513542619161860326697627112894707071482015496722785341703443864690546226249,30830530399284500837718460707812431,6302292201000083878999723658592118767940743364809042736276,20528284587834667214339868825662615,51629113404235100944582464162061098322545245932863571727496345,28383000808003156729013714687310614862412156111664626686696560701322704026,24339961217017412576773608484189339,162184314865784846490311425783475123359,3733773453414660228882807436448,70510708984064198244735027591589494482444793711855881629775009,3109834742898240070094595470499,10385792149422749001145461331375272,25962752060549764190501019967272105,748378731548155945006366071413098207939578939913450685,28383391779887784788655576419929543410397176578103692235455915162688861374,28383000808003156729031676908076435360291221084135477010628127262969214218,6302292208307815073090269979998657171217543186020761384243,2786653348949396088532736435278201341233165144101801891716578041463058765165409590,3464721782338263710746506106618482799045643600848721962601708467926402,2416735827854622320783062644100,28383000808003156729031678369979567793803805140065308102017388432875042194,301050276248127121098683796,2387025271191850134064002119062,295012731564574978445981150,422939670867228334282359952578489484077557127855443057424102372832,3367340786148932443003937240559,51629113491050126907805774390575928290679799826052360384591355,1742414545682050165299654385632449070642685,1742414544708791612360657085520508790158847]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 642942628955287316708192049030079496028608897577129314134049925132344070829118029995463549738809891135202054339302921494737037863259818989890090122995262218647478888863627546601954713251189244873817470971552574145058598474757373525314048223411745836311714203598169341550372233655929258196386966633853967534641434729176984838618227146593412746098126756769112585724418357606431683116913575872208178902484783245673891195981870433419028332270176905130750147778810459562215706875780921483606432307685535223809525232563445622112444658582168002054535634875585957328393885098736546117327257366531773638383183008260819226670569117282820141021770895350144676543316609937915556859481322918111962083231172842519837225020175807438677014964183973633170021066562311389814487055588633404950664688569577719536917424387711650760219071946656563765217267008149003530368706128473996720853971559036120563216755773750251633362248401634296198018853565100328441722815755362871332920946593695232432103361167020977684579978656753558575682914238691434782395053312245632232165331465778674010928526101788477828790607056909231705598589461801010220723979752568904856648267450432377183335972929943298648768714669703485140999985267647899451235819873615909352839498495261679101911208736368179121110420542090847676035023272568199561724989394199962244573451111381980828560820540980879094805654354048314609766828398307054222697112005482782687894503599800357284075230293668784638689698125409634232399700018826838484837767959491022324551172272685817321137040579552326639172938815589801154941323377481378519857268179782790959409822780358116031464095318733605568130741508770831367926207209481985827233474283531525457489874189402486257793962841582227442614579278817313713406972784519107370097751048373676195900121023317761642103239702200729338697701409289387474534179858124943755302431739564806442244099469589133771692288548823820618863100455362347095362091905449788145096109707005622231002829089037008688275373376485237174357250265605053767623318796826830591044978472022216857455482213046883702585878734673959475609896982580565645127128001423018350712818250077161668479151196035400132678001704685488695776836410409047163991982999080064043815680780601190060757312047567813411359742474527936681646718513727068622632008289284788710245623514408438654305566660717581248224726899524218387627598616559925274954095348937540874423235974126322823272536314400082960525222319344068754410906423294531243392916746150981810169621976343602532659619931739070173801129857416186430989340149123756874613246902190075560856755446827767100601948657995930130289264463411958962484930239542661606450579941313363055747494349139791996807936485466956357339972210940249967886234395600594576727514484487099995918499081946778524153575921568409363526949591763641858203455400056530554802871678748557438620648772297951204980531106758023552857851320528063354204721618402894834704290340053891446744412832695381123169926711143681162191864262693955289556261427345161083836611008700858961973877636893035926675368367927398405271244680)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [25962752021863400093065534578931219,422945697007493946938019557325243698600368258834242211388281108002,3464771155711325488411148138284484664764444858847225382055113080485424,51629113404235100944451775129967264009555232033751973913474610,4576211425201862197,2139382857244862179753859855929,291380788044465580995556933,2193797852054337167964052918461957381447035072005987757045682977846415078661961319,3783299521305050683868794795627,19797889998264751588655474400474868,2436561008569273250905637598965,2436561008569273250905637697270,422944693088150856444391205213667584159163532214514841098686183323,85080734083975371739830841334800856988,51628524925955447460551418251951286349357245922265417307699101,51628524925955447460551418251951147700072845959674628605786014,51628524925955447460551418252438163215048028842862143268501407,51628524925955447460551418251951325963438503054434214079674272,422940876193427025596837234670819325220568857251854006768419256225,34683500108955326232482,34683752310534458980259,34093276356190658508708,30256281531265033844645,34093528557769791256486,32322316867520503625639,36749337333016076433320,37487819466751489390505,37339579102378276829098,51628794666128209031342073973269697704097422439529626614413227,33797732176031713474476,31879811257309774591917,302267762221753456221337518,305890554319074137398359983,276876482852898336198145968,276876482906941517497284529,301058836402119036642310066,308303683645916501410690995,284125610047548080298375092,280504588657459513487669173,276871169560024179972159414,422945898585956130934648890483274343453714643090134352153917306807,2505892905800091855576773015480,2337507670063300966395765471161,3464772798604608487698159310894285249225807611300741849011592499607482,3486192698523052831414101718971,2505867515848834523959157995452,64484691318092984711452673733724387833279393254782228992178113,20203538195173783657722684865165250,19960010633063415109118804873721795,3464721778320697848896646859035021432402061920610627971624668633544644,28383000808003156729031678369979567772535913798784369686927280505969653701,164842852383184686497463024529152030662,28383324416228645047917262303884819514464495518265759035313218843906979783,165507384894864844945265943631678060488,85079273245348761317871070309357369289,1339506933239945138193621799231560516810698,1904750941136173956499271755425696942254288423539431147836723242272938917545064396,390839825546686229906995124795329324027587829666207999057109803239330596829135,189993080028248284840407662472212300059995986726984877210561364140313527680628860191193042,156867727846904408840717657774124087252,3464731657776554193689290804834775301207608814620294370558099103987669,3464733303281209570661415922988633139043434210081766627173880913246167,3464721783544031229238916568882682467676724164198241247299878033602521,422939670205175293023537482724498794629303029386910921813304588250,3464733303281209570661416324429270631176321619717638407245989758154716,422939670205163312729107056613013734364223548178252214194509494238,2387036148129485328607315802079,1556484487813726344739214233552779939423761998024548555418255891007043904110008219530892818414,8578235628734474628466842521962136768587494601087481746269251418029309301979315437912707901995007]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 6363159453185018083771261527721363331966066517896089860096672335248627815384589167122992136230674937067307101851284826752370119491442017984068043280242326765188526086427571087552750052257976168930756559923606806157216622595358525711403086155181135765018765250456764839633998310591843113401905161037026560215023337083941798734776723132747706058226731447971785326592459655353799459385700484967993972149355222197189420601824574051740577930073715363582957613438408541716479674230299993138536211712995961407973356589149395514171819430625510748488796778089221266333532079584587433014357562696961866978659971933410512823119908745581021090665517206711951304824021294159762582708194599424325672220160368036941683584883738935867597923245535160320405993601892417195211959142646113667386275026044453895868890650792774616123793207897748319874886498855699006978270999222531784268104675126498512986230905276820575472526478357938673592984978101812232388226512186785578338838169257039990591044720963938209686173681313337372204069580303690604346855960167765981994775448367291638663008450284661692386988044227123494247473443856054416168666692578321808277540012405610725430415974401669839535923690583119271134115501262270489743212404294933783679881608590718227385094609830837274780762145018485009464014023770265489956958151187328649335467167598076133348977420271422639427989048886349343824304520001478258017285504829718323019073941274700123351288134867631212199250077954113365786936857336188734196072725279497788708510174428157197299974885294995786844760652142638551429129534168063894844188112990383268171178345023487239548873960813042736911621748856913661327384059736623493856197165095897629050590569550957332691387514851090029837197896314272295803606132645314859581086455971348239628063723988996099210168684719224810278946198525844879166961075239154293054111962134885183134071009929874257126711315558267016106195814711039957897540544760754498268091560131840611073273500967705044575292756447160341995709624299966007701048204921278961523375887932612778350030308611492781971939506795411094554588558218964932011183663761204465791311116891238436813075456200699512199978205463973402480894449778690772796405681913363624162649410209930602886750479223887319002948020734728366802572165958400943877933206499351173858500439237390906482945197144318781587385419347787835599809908729674270057671019459589343667508476448497797043281096036394140457256509366958307131773673505965040996379885277929239643663632563031409715916831279519046247048729259120645892235226689941538076462143968253338053635449354438451031291128232718004584478953541270525331697996349042093264763279379653622077856742888165327223037303436573625228590386080788729985860561058369920517665426474521959400440800868318789661343159076096237872743625906672894155473380184016906168744407706464934491950535937014397258870886819273173014870200398606994042333975415169753538238709171871976936088157916739354036037706310664634461212181411681250708261904406897984835687387933630499076538247625486692007265349089662236502023686819202636)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [85080409377202842645930999019253577785,51628377710591224698377326246705778120632757345958260402075706,232516745622661304093162467351674307257480887841597359199024452044839774894141,5174360963117194438887455758878790776087787586,28383000808003156729031676908076435375577748713573106596348655558745634905,28383230020212201087035168196851544343049253933183435021015868538023622748,422944692671216285068249904385045813025345944673980112510615697721,422945897874749481138948786348270739235570766775021155216751114555,41524370744070352443050391007635017351131779566166493939242320130764749117,422939670205163319671373638405993779570575717890268476526243920209,10304662511008142319449672326232410,3109815399789960290060316162409,212686864563107391414068152513990539671,422939670205163314921493317080559295408600011562150488866621897158,232516966316723830487648495262586071839285000133976316000013273763383667374538,2218584417930354284948023720395,3464769504380833092103271836599025529705653909713740759784133955041758,70272906270593314754676298511016711384300862191153235638817052619740651536048615687338031852722993663]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 875968235436668006047302649531195880129853163895369707188307478107255595465808616734339453219248789683094254069465617063953366284660840158454907888283619650550657145220066499389814120275384969333312831532725502235884164946102840442410262307904484727243704089739032370583777646248387294392069751592861297129155241917889137496648324357101721133487599086991220491068305912244609526079195803897522859608779453367320649961977484917465499995132801370307314158845637064013155535583435080091175398470294925986477399380940865361851780537471088397887152366124532939132857623226083715486254091190271425364761318555135973837348694133987520304490305601352266096179950384534124886023794161668493560662315263484666187021464680713751774535299533234297480622800805224033231654325664550488272326105140343639446203853961248209901953547337040435604841712850822739862296661848445152881509883974191766543654121423417972146513202129822654181681446313361736674521581701339178143491270669797436873889816323850409786988712062288864667985421540123601382045875877255483831790942413755502162618369258384644893850968096086309368890788064829051300878692246296965446126210575100373151968913020771395428714108101157024398607276650752303915976412603841093210352785891598658558984957462288595816862801279057290511840648729028263073365396404388159187122024356822697812292353401903759315308760119887238843431054212741288800151417181308530793327322194234526413790488342506134084289791020244275940767217818528277211414935639113373565331405646672449287111341282629623624779552580126986370578103992672414619663891969652364130988064765069548495858857683594424392469656916351517170305266174864123643090446533504479410433812364281992588916446173025563111857789523049978729817571850563702870332647279629262343510023360193480239705727984175989604841540006436832494762738253391996225798719775671515529681441882882173265361720483943753440741939604126943548479032291668463607716585527198632598576310684947165926016286247195585232152660396707554380675389849662751142513307042866016812271650450540151401755522299222408017500240063548748124052020791119693543865785120084943732739840855299660268174867637330492877175792701429795404339241256166856576835125147332912060139851167176760514577821303389757828471703471762946216729471948263092131459499712246665548992251934410458028998813748248615196286662461774221413168607067844652243138713561368332911370378788742421631580438903195031118890012791757589569499419296498942522634166706962741636797334464160299705191046904275313240215371921792230875130426118032590346369753858578095626356331883489028480458457062738625937865358785423061505206452084168602266464542229837210922582338122873712130888146698726413826336472055844979230522409472880118929175574701233250943151077906605481222114592402086030865613239339989200247612451472802192981467583070120900327127905058757003876333239523125953267123546527924949830490705335159560)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [51628377710591224698366429899074407385349409143870422858480224,46773628239752292383868226116718351374027879922275,2505894113692605609086530796132,51628941764737447369745643278414320477061267066549275691629158,3783299521305122719464814525032,84415795418963151149918903067333933673,28383351361365771476911333844811690981536624393273264967683890954353556076,422939670720108760531242396684433147922373824775625907415183932013,51628377710591225545821977344724942510869388032869946171996786,11330020059816711206323768755378385465329367671,275668147256842928113236601,232514868253286934594888705143325956830921078594107909213218410078278981139069,51628524925955447460551418251951028846941805976662286065875587,25962752089563983933305315077929621,422940675326105637593408521360813979470096161567320724409699678871,51628990873446097569692537505809162113283212138777616216636063,422939670205163319671685892402228063966435383052351810953431366304,6302361055265801680875157768788746832944162113035883657890,51629113491048298603462400112652663964371379518077502005492387,2831225165319041770042676959422196061007154672720944523135774594626772477884545844,2990990087325772395229620812655,6302382007352917595758273331265110584204343995283297549168,28383000808003156729013714686596822208752358212436019608846816952988089202,36454063258862667709304,422941679662461129174889641388639870015431849596793535247292447610,422945496557211908652695517539212589853856820456846090976625572733,3120245838558171659951017075470503056802417848767659025524438315022803424454687633,51628941764734523964910548633632149768201311850804057721420713,24339961197672090489566136931367850,2931576218994883743416842468268,3464769509202995943686536550811050830988475530834449916278246573226997,3464739885298801322374807968245248004565738553496387241569303116266486,1882534243719833984763327297610894864452984569835037940001879029350836184666127359]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 10980187365527890834844539404584395595899403077292495367198726357320901406204619984042119898258967883830582583331720873291349006912452388732348754659955791175850893342038352072605530630088028192153417255694876659323142819790020815004086562441329270773057212198996833494405068386312469674742620484167527354407491766585705297167078446513655350413314505375026400312337637848195078312862420018789692038092106477104869528696020141264888462269314901539267616400486678901388875690095506062047327604911232164088573694157433619426322944279101351161045884243750139837573102053580526231488309759951674414319939969615484724233235830917212030197226354659076210552818572304368254289981625469130048212948849216786554637025203687917416597376701717305693973181376116389535358958696100449655519735860081971052606619647688719375476031032421618204380937460240058732975002084475833753549973792809167494178008736651354107098087755787588697258523954232118326089537514008476696570077325572109539999226269719407238046370231145489942596767742916842999778872414569929579332906118043995713599403968806290525192014732704405282013022892076956556636250886990554277699925985369680962743630139625320849374770504972002203270500036790533562833751689032454684086540442969496672308682632370368721481184115552309295636773792653209588121617473449283720720742115583228903056881773119450038625810105428251117704994766705931820558417127253303072576055029208773062490465122209588303726168470450219444755905346907934919256879157759002479579516358454940956690076002287538302854597762186077637681018327940255471987971788584664016978849251246288242057437501577452425324603329260012575073058443784931744776919466039730587776296455046112829206481081076398760525307537734566318336548576096786954931626061950339268945455152940949932643867416967033556281486066159720506818388557854898040801726609265146140518256484062477516098876517791148161413097886413078046228470170414518877032293323255199781256680134164284949682181292327767774608384598145360335092906948211909206999401345218545647699911945698537747848061428507390786776121493170296965302311467094367885991689361013474852501133267895466249267360328334454378645493389088904870285476328240198167135166293319757976830110972767873190010732729752574233690157775681160370213703041661745452623860495388541752894313476661220194348024485763152787043991607611435387068319436622121372283472402815029892283609552098314622034516874822886229900857239300746049778353454804727399858232937524020562077378232889904112475183061624826306183151615279739929879035073589408084933315284302892473920860112682280171581995516849874241085846340981940880389010860961844902626528219163097230502753251281401824099979840207243881065422634530498499054031596124996091293599974738814171495111292617294740718974846897511002672183187780760630395933649348440136141843763520407663846766174222892004350150060082915557200282948504892640558555828691718978654521292538202047712)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [232513542619161859924080350720275880030784859295946397596243380879343215393848,307100218098457712105700412,6302361055265444819935369706253924532251010584353801387069,301056327482821820817914942,3464721778320697842898643871749266765471273837745071136659923558251583,51628623005671524557481645677323955283848020040172653796801600,3464762923568592079976552351638607757840037470579123646991071022300225,422939670744652637717238017678932597405984494997370293761937914946,2080055731869835063316160683557780145880133,422945496238413913439424126323282201265717518255079287939664854151,51628377710591224475331738707441406154379876279085735074348306,1904750941136173956499472671730066089806766921749525023533142829034701734391299347,23071979748529482113257142879964565218085412817453034571785224539566719650022573784349,4327494379747882850354956768656157275814751437449399874501244056026402,28383068260531997315955836521370636015371807752850152043685690160611999011,3464769506792147518589955046646985684959371018467923724176333661846865,3464721778320697842899374667218425268020827205505159877162585153650061,51629088914249694330912811484050166691332812073993071194160528,422944693088177806535966325839872249701273661818670991288768019857,51628524925950331847959820303675078244223302912336736233504146,422945496459108248794452601090866530943937809124252744358090915219,422941679662470113757141813430609506326250678861299716913175084436,84416120086082913803342902408424963478,3464721778320697848896646903647403524391085102880812692868417730166167,15603808676111762531328092992559028047739622561822064444312281039950996454913998732697,51628377710591224564561962694682140679817784063987136716357018,5709682305021128614982271691762444252172271018,3464772801215882809618652954818329166343508429210743183221846447537600,3464738240799365009346336443558950513222723332081315468799436900941251,3464730012271972343575128423552562027419677054646080242617996257672653,51629088884306447090230058676135296704761395859026603179523535,3464769508398962867414108458667265831323707569297285945916440196300240,3109815400085126236027799715281,28383270468361733272171182846387504781905563627527421629138394986402692563,422944692818431650387718136746737674501251090283114026514927992277,422939670205163319671150603714802146569347166208844747318967942618,23071979748529482113257142879964565217719814378880280246638993792200294838363086667228,51628377710591224475331738707441406155588802098700364249054719]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 428516225037915277759378481609538977512790382926268740128565733285124039169383747911333155207349491135477146813975602306247459030373068982038131578812224282499413100497188248219156923479523245592381519445319445520050543930476308090672062731112061218188223257192751603539501837632857597519965107428729282026590609372086056798759907184411415467431458985404539361073012735974323336530599137169181103407571811266546999677555241005972948530494436061976178408562980844370881795621120804794444408150624623870834320497311748371855645938707629569114011013625114590762587116212342548215681224741012841908809187977033785375882651121773793778721729121362707813391804624177796552919122056017319269946467247173182057214861945686842698377649289146221138582866883350670668489594017821395540895886565418074090013204056859402818098006718967641065624035730079476554281917436111732357797398363526992713199068257483717978746554238507913582794422066870547974568669284946073798791920263017645606683861253332387042998657284102217904674708640792350205049625572806689604698260179292086545826376061822821222157865885260732712740615941786118409712845629527518719645049062109879219961678736283683222442236601218851630828186467413422443055748625719209467491976077777507292537577752339457453607387143265700102478807579486720905329063738823597805322120452684654929152833852739644444801145208194738790747245536257352564512016384634187794138158357055183423069840882381418098148716403373549037018497189543780612886770273161909492732809359817801734354695031850446392939353252058080984681369963287987664983488898231527472133716569313674572472332470614350305959121004492618602922888923550114443845110201048472068538012817445171554460115786175648064424023588123347885098607483703013669741471412667329761051001543093909663591568204362806800296250599278996209348306454674791440960579791698857429084434445235382813572078967768514588527021775820519588875277836652990776835404491825906645328624217832493290869622515912377873773861531910079387956305633994250563579372608093964251837541520296290888279138301344029564312055209617921759321122140582182335489994092481647732084785819916143652758292975885624202332211796918428293771971604367928264337194900640580171044818355519642101637522609379560231195992631863600516665842628318523618022129465780747972952401048309253467460476797179548261126444203467641957681083930721516255381495341484762134720002872985796650635890845735629472122260039463879576546524465337788275374068389719362594994917505255365376677448364748603145245359487865624480919787776075603510845675258341021324080667033252010805190274375668646638205916041281402985031402203887683537145757067766885019093240984310314134503687645403774538825719863906566910578124515728733096951243502160352746527133069442945712227676576047069535720559066479835635244173875790374157130998645325750500810985886541037804032136743782535936137058058814029971858986736296932788120185617462314655572050676)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [6302292200999905331461393885185718523376283058203096006145,31436620992189586914818,22828264234593452757260176877799025385920319576091068622147995424051738180694624747012,28383230020207781786728111778199262851056667840236105072231211578967342599,276875449727126210991504905,340167645135424327213468803134546062173140640002606458127871169736244777500183,15603845731389569866843693686959393758370866316165147846408313285146749968614163365408,232515751838598752456189297021342424326710610187127375052456835815962366066212,36749301304219056881189,3464762923367798405183324665545202388922624726353500425274575154986534,422944692892006404683719537213297905639884474524975362249874882088,232514095190289644762521910112983578536701605869939678189638302313837698629161,149212574642645780183693325789266855355134478375585700051903071288956120353490929491459633,147223281734089051187510824447430573726984761609261797541195715200308451150895670702784054,28383391812805308930795700893950258071091168283152851226380824105796386359,28383391802932281586946293988114649846142546785091886517504962383984868920,232516303816527062210631241949573766484533536088267465018262943424193389018681,28383337859994450389287286426817897836816746345422175995562363300499832379,422944692818431650386781456430458263250410286615243050217389309500,3909590726132743747,307104350061043831988174404,6302292212327792053085740728062755175961189469940704656965,15603845731389569866843692682525036383348118142935200542303404141206022258694107840084,422943086052041860309039288147728019200034025819762070168837963350,32470161148235592416856,17525953113524102995263365086461529,302259497341767511475600986,85080734143383199721572292067683253852,297423793991242603572084317,28383000844207672591828354883791961995791686313176282236417338644284456542,28383162633512583462580806353935279074481599810404005721762766868213284449,6302292200999905451244111003860731017100559806134154575459,3723878398533314187198811389541,51628377710591224698366434552751596485603277896023546927136358,28383337868228401663701143500812264835062090706213103080603701824665304790,102811264798344451308850648143490737219987874570762388032934528510334400522262323664767108423699185430,232513542619161859924080350718448289251364579318357688099645362912977717411654,28383068260533403901675038586339634395490320631544480994910881299374686084,769328625876217290540747337582544722368596091408891832,696981374102783336584288458179772557344699,6302382007352917595758273331265116635769652042718822842301,422945697007493946938019557325243698639993227359798741156454776776,43292821979983510600235497067885031050173530606715400066254483397333008330,10714357139866656490394767991514720077630907542081071797400631717285814130770473399407878140215260,25962752021863400093065538874392541,1760186096579188161536173145624679424816179442372638884473996965442686286197099557797915148287]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 1087194971140119476374305068684343131697471758407600320637217100544078380481359773387007283244400230207885226799490053848497403810955173354560770594415264757251638952677193579192972493695862764824017088392359671062280948650758755285246687221362143026061954692000672349754019654081178895827450992523134920817375327155704191226539048005157016403062417182356652269142731793708123753191600368296609089842571987401505665780568914283682146648648435786840567798138190197452919999356996640799812807618382984431045667226562949916594437869651896285487124445886437251517820192379679738303519448274458044929883677459973930293707330239306717674730550566813601461329627257938614818762439530098859997414089984248933010665639341770657749151228412359149814942591871899660895540837783181504730974384555486000350270617826496487545227096239294942139005257846421769260332525102980166048338178670068236109357438082552104736946329493742806383019671424487183110679669998423270608474074481290058195003246836011010240991646109850035953988700228784191922470146454381973437814813799821759745295656794495547686430127401883087397614494751496114792554530007389453851931839342896320713013462021893978600300519310953024284438341580510712166472975748026477688242696761847815853473226984107555378628015462448098892072356165055279513140558206171776870050941457333334629956174905777150732219711664806670361297754872976757392677882193227566153479363101324942358919759581547609142398797772799409163560808482564743494085099095061659615244518958579655734317215400645981347786590326457752607677258249346335108810170840614363095932635132843806876225005820702277428279820205297419485184602760788289485585593611646430598224700640635945663240086454730293185943990435499949008689668329768215161962122355362608750742600012294839199649563543183922509213293435054761896502235163140072933497405580438857472305783145464393243931589096367808402189420306492467932470324727045647817467302216392001571665524067673442892235865179730744317748588873350457126534677272906133390533991943555500093190690978387406135657810930527409419327063816359807215703926933215128705754224958328358243905275192620409618674628662988556315024324999612213197647026913718433663750952724991197613515160964823569187140983141364312018567527452609620523896095207621978661594417141318770767507328521973144065548479173172651141275323456599165912137542376917353047950488124639869213621685999445754254491150294835942416190600295576971769906799082572477881599012886966122350415696223061902643999342920672335936955057129025025186632639311910134388716664755592045199169594627014140454505573004811370461593290150671806115212745456556928994041118226456744192812867700181669500524498609555740519615421369389219368332692570605828538894185021861316158971167240600978630443041529345276882344488987304272432976021311060028200265991519714427471428191592320747166020801926981497110643399428672498411477654847805475647513585620596701830542078552762476460200636627618693733166626958729136247272697173020974997502663071970817896)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [422945697007493946938019546415604517458290656010310062488851202140,422945697007493946938019557325243698600368258834080066407458816100,51628990804591831673441128389265016442512452877206650430046310,51629113404235100944451775129723785905803314301043670709583976,2476164203737996115334505775209,422945697694147733505709890678149408074099823011840567995131641962,3464730012271457398132076302441735068763701106263535814465262642413678,8029215701996652309718054416403402594352283760,65773996991490511712650031056627366643918682505331,25680714168521618997365,3763492480381408793662777606264,51628623005672621085123057428063824595115486160107902853857401,51628377710591224475331740702014032047775620351500305310695546,422939670720108760532089852229883820648884166451615455302004916347,51628377710591224475331738707441406143498510812804161473364092,11240795292974764084876422234882564359558316162,6302385009644083379476242326644869975479012150036533231747,3464767859680529457689720020273115815869933079420977111022911836012689,3464762923367724749603967607504369405565575254201792155557139078594711,2198811231504868485607339901081,28383068260533403901675037855588815739343457500196475747096020893370826921,23193426248635744225073072814237772515770226687558718851470808819713630138534575620269,35450833958894656310107805848920459717822178473197872887058014466013970619,232513542619161859924080350718448423055835770502096537313954998803146753294587,528258591277817730756220292338299788349782802707517307245766689047,51628377710591224519960454353042951300382063317295100456747288,28383000821169001802229394696983701668073889797982545387192056598515040539,51628377773450776432036425376517470653347772869619964852453660,6302337110023377064775319470832995252292075740744207188253,6302337114773926408456709873689217030168175005471167365406,3464744824223861260283457407727781573641028596882535379765502036295967,51628990831543750571623322193190775989397317840098640547168544,51629137969076798068931856007769567170745705409115953159880994,51629137969075336567294525104851363485912989126096297227338019,51628598506698978197568204103389532435440416194372661848981796,6302385011105585016807145244848554808195295169692465774885,51629088923229159677050032660513665774398670222011552546832678,51629088923230987401525013833325099758796859936423859689767207,6302379023333376872097889364351795169583763639336837202216,51628598500710839588179882989370820243950585050262762962174249,6302337110022618790433920909043689551526150805097540370730,51628377710591225367486794488474994025325597043245705891561771,422942282386845333612889331086311441845192276911833130253150994732,422945898144579456233153355354298100374677996549205607281668800813,28383418782628418389481934908889817573896719275720047548990522677638611246,6302385009644083379476242326644869975479012150036533231919,6302385009644083379476242326644869975479012150036533231920,6302385011105585016807145244848554808195295169692465774897,422945897874749479311804087182793363506177415113759578092364251443,51628549460853531478273995970966136608011562784241930235429172,51629137939141223979617388964619485528063219970168723025576245,51629137924163754977221060485166968745704421268147236978442550,51629137966079622158900591552949804364689748588466871657709879,6302385011105585016807145244848554808195295169692465774904,3464769506591280263049907977151276155824756032719706108841160338194745,6302385011105585016807145244848554808195295169692465774907,6302385009644083379476242326644869975479012150036533231932,28383189580287781232413906299853488923875284112428658166918014427905016125,3464721778320697914753008636830347623096843826855881982760799586631998,6302385011105585016807145244848554808195295169692465774911,28383270479881270294424804806110591890524941767858141197737951768251089216,1904761801062277805878984471656435816678138491949932292271273997199031104583909697,51628696580425455763292154673621744675952757919610873916047682,1904761801062277805877980037299060793929965262002628187362130056471321184528384323,51628990831541923248561754593930558552642057033356840511881540,3464734949790250366934251910564120124712906855812882945518847858196805,28383270468362135791409771236080491127312586903385457624749610555621130566,28383270479881270343482622507841657250815905511220367923003463187540361544,15603912436679669284851929158067007948353985173503769022687858476267875647475527074124,1904750941136173959796306961302845667719940859748220726218932336484039703701373305,51629137924163754798804199227356547303260863869066046105076124,51629137924163754798684418502051625007775781905633981680730578,1350403942564537833399225727999505953964510,51629137924163754798771532120132137210768379906752596356776427,28383297429953905176303587600056789265493491572629722720200032090779337196,14052488736499053657369890507828757816087425300820000993907113775850805348071583147107872850985471]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 268893572722105355769894301860388470648943275072441002280859574816138736035250317419518908307643574380477760716896558406422394920494697588824591905830985531345139193095768864972352008321374787826901439771763084908514577771908530504709929585832687237592259688288102401488694516699457501093659971925378181346816454657023674928908351049399682088928511151970791023903518449668854065344407740328676694971323356417240249756947939535580426341731948843392465515780324802824739367237552262462217399836106454854683468349194753869752209297600933099824658054577122962706676580756919228499658078602983225896383898741733296741595238736839203545892278089370240311643162610569494301004102733945139496652056050890474414090643605332907440170245680686178900023611851060804036875960191570390519831878507054745655607999102340714329974018550246085985268191538920908643802535595341236612891826252008966330380996789179518615359664687581535770721782073693974950544196415893016391210405981847523337410811423436799404752787971204894773701422670648918470954818832001635353613267334095636396532738362456392439168701964490276199161819165456812156941319632518910022639200804580060842990282980236835085163331885009915193398088886841288862210720156697039614145755460561321443136995975932611473222735136199111033256614370845232583830993020318119876285238918175640354953846149987783683218460105875449235757730853233622989981879037723401601936918661909592401783363489772572653784901869486255378802032123189298666233687152621492688972933979288101458462173106388446373746300243553834829427548811077667821233972173237163391212338321967590986344359102571005988235221480347412981882649780208089446199974955403666634979216864989408575446570498307152267692819749337679094329446672480780876280112581196614993601308348911655532721180434407575502554487136607844053325615178402232324291546852648918108983864003016969172825428867751580371368882702481319998739703875430503940234242120633826697840629341418930713830892215365727015105968736169732279358228857789159887961363987767142988724991249856039423484321955139582316170787136955278610099901645503544762401868373223298984012101050591009013991728849325869756716343138197012852140120634393507373831571314858409992539200895616966651512362761503332534532644124000478157765128407765990629370395789663367297588883568675031491278921199599855418256661634771420669020512777641776447926988308275272841399981482034337989551586176237275691122497382235097504764554384390247763171825025041496699880248594703809986689472059056809466715544457874918507901846111316696938550081057994921888945933335907027068837075889693038506509243474693139360247960914667854781658246197098210862378773174905075239409704024179457412136318907430596499595188717231344125105956596232826392999467474710509994425387865976668476777519707924648084212355917008599865355635949402944898645520505895179324938117715179441690516249695554379701778090205086871357750522530241049945054916469305573834531561040112918398354824720355077059386720772405105109165424935614753707676714988599457768390008708402282640958569451861003203954332536249066317847413448492680611907104)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [6302385000508270849448781555426223755832004627152585507342,51629064364377793236019217301637799896683049016105886725489168,3464734949790250366926578625543825621909239662201136902578940484141595,28383162628575065258165125139566156839712045459413877382150555118573863460,422945496459093271324112121926884173175362040696177721534103568933,28383203060261114636073345487876074835640760958690238320740811860127662630,1904769038509607352484523366009229648364438910916905988014516614927558419885736758,297422760919493896913404792,1904750941136173956499271755425696942254223089324982327651738274294260023742579698,6302292201000039277493372778024430829017584982765616382975]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 37160521435539792868854485615082470158460682348726984400629336198188094540821767390634023792617686975753933802934158880413914128483539792198067264905217082024231536799449335904021322332547256583229646791059267130853861333117183438105619152503083184006926604205555014132951213428876882030258355623640372269813149070178499076441102781152896655680405866782812036935068743122820948635438789252482629090407232434212840470213350541121218704021544150231443560340897368892687446779641907194519474877782840818675008934864811450253657609255946375968891234128101680589299731342259437312579442085109917712512809809146464681311876230078893950834494945788946766245925293458224864519298782251425675217140348295006686212586480903506027737591076090337751040787302544641532445105379895594022720456616898273000729599145130693778333187044356661709266749199102841203154916070018668570019472411661646488075711320508573762073622465079311236629204888074030455917324894338711803841262576175588991172141276594222998707477606110423077124904983255254340109158994741050138585900923853439810421668603578281720375145755248185979306960768760405075629057663698862233282133447675499549858641032519767799539240908106757801868324545276237159705396602657358663482414332401939619679192941417120097403628202829618399710325339803394563499902592644517435659395255982284753237078188913267119894546915192322172064067597683824954653081799788330553767409118733354791074855657603886782675836475429493577604309854035232738972605819416025776119355971985322906591212290140729081539698040340284706751191320786369159330113421397944885741188718240341372493497901133407512499214894256419609817401869026776406045810815324075534075209814322858243079843585274949462360799977294644868471727998033134774944971594778501328828731428584329879705191296437249678435672149428566642778201529152667755361152446699016615876025130882248321901419584820446062982690564214373606124560446943850122570500401481541315125385473537831143266032168696290774987023673496004886753053981384631563535054056153404496448674842137506601905557732620547314974305420665808462345121680253586992080865897132651693155113012791468057511699021684964913617547905337556071329244069501544287742534363547753273871279640886394268661243311229350133272188834488576635338038209479685211373058698237824633692078348206158808642366074416739337392358466231127760060358507050503312669986673696967732635691402537558847391008566323024265180286352528920600911593615889890116566711307428908113780471007135267996983264449531906720284666401370961759028167424089352914356185836678989215829761429745534716781382668727660271618820397613373203291747332656188632026458562097726551056857521059140019710745612059471482922470079048440641230815439288149556110750480005439622260192530648471825441663748653580393895589551457647958940968422701)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [213351479175073726508293563716667065346,422939670695588831877209768970499399787654600773553916649659057155,422940474458850105219624035037475180684089855971658783731676496900,3109858921414632362676747093003,422939670205163319671195232427788561490694015498253134349093192904,51629064364377793236013772783523586777519554212437207771137289,51628990804591831673473795493893188917233262368494233660048671,51628990804591831673473795493893188917234590660177129359951183,422944692793911712598363595432944287525815498355965632400210150738,422944692793911720636801006714498582631214364041703427399886980599,3464771154907979161709183114351550841690214506750310342325313054066172,15603719709788199969819998326032407521501076606151113212291511916568143175099974731263]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 143155614985085109128375963392677426049987612795762740844650609284702947460740473847700591959148793027718873577996376678101443397683553794496385480987510688719661689780905531055144051617270844828789010557878018602592681548690463226019285889935483896578183130925640341340704597437325909627182481372947660566429912461165302683881026751939750386768603114709248025712015924938453484311390197323847957205976241687995166490670744062276607414419833208017294529411906277952854341513612458970151145000692425338396026599488700422405161944918361875117731028357922092619731313290964549169468967826997494061496827790269223204567510171677600363761155943980039801956204277254031744715017223865848903370324708330110132933414944784949021630933008190081552529493109402482551988079679713314041542494513810454266045386397233015300597071549895061027585469473699857924021326075569363348197340238125743177001685069998336592361737019906619815560188164834674232257713683067267233780718910972694781443711076961355121198705356948257829203725291336901912185325468580555199649411778077973895342841837801049671166577630239947468636213530199666939850259143631886907353904670535606482339842354482038748888309171193096070689559159860470746337052025385486154838279791977745264998570974872391810524529545060780730292559484327366902090171372102753632388698463158262694546814885993825312239349830495738951748202964026986265202920899121931602833303053713178693686743246801082763030810234468163224197567076566950658751457125969493551175039943484741914070697352937865826477181913757873333023966893958043293705431644798203543629063399671715634057044417440980599350659264245809833617381003731035843044695828984279188340369528095851295253948830089752280175714264297921420232261661931757584966721626118829665094476602485043670129139409854076145690722011812237893923914733171693991863466872968006912541799272361822460583773373856614751724276590355270925286085115925203440996052578419669113018519123720549598049680929029280379742846915799756543487164483746822893387442834341467464140456979773205526116691860321088447208218413669543396430472510989820667751888863976409647121166620221389086087728486154265485313546995221881132872237495581553675904485137700322469193300420844131606154562389760167093992744289086044230092499595273181407369817919781853971007576255909096849321794661286438291105137236925965780399210862425159718235969257341014367251494858571070955143254948531819071027146099822244553974329933703730522947782464257595681617176812598103480016603795037712154225360828169825268474309500515371827373642902183495948897959402101474998110626508390123642335266085936598619123001670188017760826180357899128518275896784525747346463930422652566375858506374701807443014908682464675236638937631193578081379217373707583107535684167370776852022297940709024001908533351451642)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [6302367041576151327328344176500633412748200972716581209933,6302382007352917595758273331265110584204343995283297683286,28383297420076056822078156642507496695779147716383620613620902316833916759,51628475886090100734686696728132495634580049984084161871103832,1219691643868926578683258906216553591588699,51629137924163754977221063808236958207994103527664887679305567,51629137945127534686124767317581778602869115218679422721607520,3464772795390413640108044030342599771961814058552724867368287707482077,422945898218124271668069452570893332695893731126713616040448640994,3464772795390438216907745722612426035844685437780204840310631706806258,232516966316758390703421729451421178643990517893846900557015630926789158520831]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 244606236327201491905392824862681623890356910694503828169409631919373846819103660076716002710451340039265887468699955095924040750317165304474623779560962655018039651233989200108773501719013557360846615396526313305025836248234115272506730466518004140366377584092648858783158644661183902265151396648106330136730957669357244665242705873354026771208927496406244795266799723495654757078880122042351111532235431688912468832478475948174902827825748598452274589739145656109025592336476204826299818456942473391956214871016160548346357360122350554714766809092758505314143016545053970876126558683978344693703333218147891362763467025635960860036839576763679707315830140732633976820128590495852908626502618844003641797429702933803747815300865322040620549132103671606824604830696278524158618998916464836064891137260668141309489781785315015282855359468676095755941000164888601813890691808534743955783466964800018380399175875892572019340370440434585366925887300282707249006836559646692085406063226715725900893511190085564898365746927859869746338280572289922168196636744412323618466646574012687822589845451413452835163159494300864386056527169376976905648313166839552332774177900999349301671090430197493801847886407611723537543358506126620874711236806099568105890192502612988196838491901119241511994445526169656732960743632312677702859060410508371493604062407792971035757880430955795425459324911985237934108318131246365328381059146540068566399854834558992367103269658805246799242054556414548544095795986725415752769461763447677664118954070548175350800281431349667546590484149427673263625247311966955005068814275526737975889291234262943994099664886476029275545784399907296855496416609225370181655533149452647074716183572887049824037671071483973258716980887802771865855472809788734013936965555346092811296100262122865658810669469520210087256972518082729016133598349709440241320256271967454394918229305369056029186929353586618190917444194891418692957103863904137359192002667962134812793623414513865655133653883160158366827516030444077611429118460775224040269991500411184124438657320427691276811095142504753418955053479976878933163159580798259136429254109805527944442518524264503351890391978268487874742136822931351565232330426267291018771930551651784608598446079079795272225753403299425674217882059388021931498527009238194889294747661066459061148441241386174491447815741932243257159894318682127648309503119882373889397952551512967707864316582081886061046556686503344373528602730461913401175013608913316721554907711586298063754036338791946373477329331733178673829356284225532286659721559268544963275643008272435458802278041831859821514007695922730482992002383581580572658046305716282776642499214133774046155385648605032750199292640658221894936177676600239281362108854480860743663055537055464267829932086348965157601769)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [276876482906948129599932742,6302292201000083878983770245008094476862625693925337090375,6302292200999905331440790120618838723263196574048089688394,696982703330798934585419044165379387541837,3464721778320697842899374801022896456608368103013747897373473958152533,51628377710591224475331738707441723071865636614894627291285847,232514426541520739396155490890073419262731329031396696169438219042326458550617,85080409258360598874534492628937656666,232515972532702417870703648768417226492453812426644899236770017194924500207964,1307904922478602646887869170016597322981813542506883351238146464637927068661483847669490010476,422939670205163319305775041935576036437989491325093324403982092672,1904777178815598212097151350802544647367501460639557101546972606751024401815193988,422945496140277328872473836160572492904598297326557245651815385478,28383391799641272472288916127038470266374775690118430291959866341326735754,1279386418809919841680110876458972694425816396490391405570157429901134341866362599309904431501,51628475886090100734817387089292115987770569996741001551432079,3464721778320796000455395949662450727712426910200943046482484010043880,284125167235565536257329641,127825671862583124901681216536543399716404930266308219413184323466244976922994810079300095]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 1478213978023851598652999239358384916866742842029001340853431747438964995885362268194976469527954762584705517967606129402501524448009291332895791133498589977777120775088748426462005891369713743511083642724070468903371919573660880601046892443671983403713211613531049764825593377193861291864040717041281296538939211850652936867062711976673230427288986507324734165246958875641814652325674177162784578248644956548572311939042449833178020971926781963140427181573646732887959674728311937448262583792370111890617935165865163107469155657447802254728655459396233001330511130852869709063856551328328346628383001787083285639384420946254279303462137875356260142730846295415966856986983793994089782865916986699090168267576607589972500646614699037583567422080008619799836357312135914823287882123775037284445790379635461533544191899273422319266077059121759690496534601660448010916348846456880785946846619055157862641667552557499415464670880696984116042555224720169051895674126868505364630944888507556280589859912612383150302994411206588063308039787510040729771824513048858432722771637106029888304067774529634089744901371443119464777874812112587732775049220871448589890230864469187131285028394644232137107972473905436458289293729946047518516617445807972188102431913007483164759613715411412170216806387365312237820393234115561784212318528805013603798462869538533174988481697683633709418483005815847036058878953938144170258012144377165911744203115752598344669687148770739588481448686364869702755188003211390955634185803789707257526756968205013474292259218903105494285925538989704251025503872115805681691937929198630678388366966140741435642178027384972564179148066948412203052080277046676440846223870919182082105054296769897379459278322749842343057676779534657060068855482859883786694750161896780315944624709941590554623448015437800433486838051938540144856469082793130590407428255941473114104629531900361455487767481054834952021320976817509503495501390314982557048586644398590509392509557288677625427712187641599628094357362727900200453161496178290140926648417006986958898186165417308642247777020425756730649733178776047352958438797025146436006399296851175868997833000053518991855046510683193457929937879219956168729252799423129389888998685198038315091751791200944847264722342605246696782219323177867376634587083280580529388321565955916276887317172299623149718864147087733044140269870926811171275332413847998047672824567964309534913281641568930612610012683463221394753826095561767845952753020917660749681132156979325052512719825633648188640412176762895721592042910590954518625255617998201776518349424290165904849036743365264670954604204725950972855711505065243085342280878637376191753423148359219152040072045687920531080263408011938725864535883091388673594121312817636492257547610867543272931433637678171796884275407050939082124204536935578456350126848071033349358)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [232514868293735083725511014495884859495550869267594813303530576279067245300416,6302304185313732999839684415767331953275572708445451602625,35340406017346007289508849754856347552245670667509063019885175217536781201,28383391788121735964980734661897918738080744863290000774824687914690956183,6302292200999905456688627982080535367580398110745840995239,51628377770457621078755489681576561801969125625476546871315371,51628377710591225233584298046836268046090252300731542968093612,769322778442371256279393325270852712896251350490172413,3464721778320697911752909188137729287561285910194911788704577119734783]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 1057751144030394302895217693918235494715200225395161842397528930392436335751060181231915173440822210144616492022897554605179410480495216052984098286239205165141577942076604426224525364255159346707685336851003497830209393341311058461348035579469966651825404998294715566558838793718061205175705729078410158450332599239724178603548079211098316925466607137181586960109634318366810563977372222581012358952084096509634822534930986115454114520175938783876667946155933584538425337973724509772809059323096129431291523142162347004641491541037686321007939340615511210704752192236604618516409272778803738701737379287052406686647670439615073786778477693166462119238171918270134719712208315156475837979829846426456395428665944265763996915650455905518974147583879892991832211770901215505913566672024780183885460956694578013790211840949349883331035921224718077959410660383694648484721875372765335997718768118263326164665142431869259706152979266328053915474317810712303246859373068629671395152557060970324434197019806062330289145360021536697830340895263506719624279861945368105748685614223851506605375029874488075532051107867045393315831353382924322276047283550949219321965259369976371406325214083638204958883798882070326756360304840631714378019326678538663281584659578094664390475370623436641279056540812605983466134946952449626356460591416760852939709269559241953484512677693820823890476944676636755215877044713463404089449602790871832112951312128506303283715269781309452493281113412820725370193167920723766559570504543106714046678421348873695106928838071549835398899992650151636105182158299874513855307317194655386959842239083519715913104186193904423255575616255685378848698362742730189236478379876109074846391671594611835618317914665158385487822415780578280310666318105238877400569581777236709845719640425222535154922925184136254629183871137182327356525417683833174220086387001558324081356938088510055146780938009331940968196448300763077747489829518283447906740052215377048102689673428864036011740446200579201442882882695061633068794791388897102693047396079643170916899096421589916705336468694969815010535566924210876649631808813819540192979232767964044283059049524861235306240916878517525181130798874776543445810537345322724347849447079188262599749411686595779584799604794032147609657860059486380865280911998904379473813903700389461321310782763831751647110749126954072119005111774785794291087309882358008208826704777577782831537551736307562928139444353615137214813104340181997185918981097844361294310237329729378197378316779277517556628230084248127130479648458749456346925664811900217254657867778632162523222005690706022076594964286878074170793743869956273821740016447479137193059484199931680847085408360437157855690896859971971261004659474311635355880509004043377885469033607235126366005394075521736544403407232764724871197435220)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [93911471977828522495043130526227137804718182387129]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 442 s30 19456 (Replay.Compact.unpack 442 19456 95403068677185283524730537842701811748574963035571292960810265072565123817645191054436116878812841112635948619737125893264580021146236346242706100531159561072371336514375117212168918750976482451917367555651932074015362211885865383313568517845017088323032933155139248121237952397276529221766547907102853141198984226550594649374296059855032196703953917208455128901032935312756592245603864313461915683763983331573501191438486395636271111804063406989837324087783184841416800295579135653123698710160752933431041215667485062705399370452019844610206921937689772366756291890839402642867380574108177810953815634551428776626028402623428315091294575532368768825958749071270528789805398075565745967444126892219653625427287585565651360197417535272161591429142606942695573686307384671491790920293449481679687109774604917639235997427319525903737485664859706144241540133572853550805584305046845553798774004416756123942303915845923825583774558388257449780935087543894363043574431504573406463907648410437141097743213509691071649965364241256140113014030405758635858489947847663904199869097813749604927021286003800023163041203222152795839084311206051554924636577435190106935423765052491112137525447972211864245665559697676668235406568122731147293150431550365554767492123272497405215662272360419271466835431209751605150219382685525078023302891251265190410396014462934722699349697100220372346267247197415959591216183625257375602527004735982731601233149287781510281033385482458908187758636393036448583659070165097353324582877765782845124321903727406473388926047396585069372639790080388778733977228733436963670826579539122644582106714155525069130816712658995323877142826133531070266785201374754066399318564037062168119439892460357317057433858502567388617701882348542064629146462797847020707652169549275693949600840385983779699202634975355365423489358836103689352433545486025783251890683922137956102311715507642342226167616065804636356139557015083824487806687596106158588324379419184183643749758997567132490835114031345956788023749009735820602687075270039454639293066384311125820536499490537210814991459771579080397897734632828432834227937242806464320682453852796777796884029266001670329639799677189216836581378629518301436110951042200363972437317327860988991297481012184116162077340898788969470241698058747312113139732999015442332538420823612003889438066952395737948868257321004615189893095864135661893294011438305719066067178483100012692902527920748358610218837851962313824859879868590670082476573576996353)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337520581971511939126372931282717407030361726915405575964590080 := by
  have h := step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))) 19897
  rw [show get s31 19897 = 231584178501592337520581971511939126372931282717407030361726915405575964590080 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1.H4 := by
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
  have bit11 : assign z 60 = true := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (231584178501592337520581971511939126372931282717407030361726915405575964590080 : Nat).testBit i → i=28 ∨ i=41 ∨ i=45 ∨ i=52 ∨ i=65 ∨ i=112 ∨ i=121 ∨ i=157 ∨ i=183 ∨ i=192 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337520581971511939126372931282717407030361726915405575964590080 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337520581971511939126372931282717407030361726915405575964590080 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337520581971511939126372931282717407030361726915405575964590080 : Nat).testBit i.val → i.val=28 ∨ i.val=41 ∨ i.val=45 ∨ i.val=52 ∨ i.val=65 ∨ i.val=112 ∨ i.val=121 ∨ i.val=157 ∨ i.val=183 ∨ i.val=192 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
