import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
def trieLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 9866092675) (leaf 9866109059)) (.fork (leaf 10939850883) (.fork (leaf 9866141827) (leaf 10939883651))))) (.fork (.fork (.fork (leaf 10939949187) (leaf 58638879653990817760051331)) (.fork (leaf 1089541) (.fork (leaf 11545476112387) (leaf 37934023614467)))) (.fork (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 90719709601923))) (.fork (leaf 108311895646339) (.fork (leaf 7231862348606289805445) (leaf 39033669476355)))))) (.fork (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109411004637315) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (leaf 1122313) (leaf 13745036271621)) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 22541666230281))))) (.fork (.fork (.fork (leaf 40134926082057) (leaf 84122371432581)) (.fork (leaf 41232558546947) (.fork (leaf 41232692764675) (leaf 41234571812867)))) (.fork (.fork (leaf 111610027925635) (.fork (leaf 111610833232003) (leaf 111611906973827))) (.fork (leaf 1155085) (.fork (leaf 81000834017446539126980612) (leaf 95117487743109)))))))
def trieLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723245044522893318) (leaf 96217938927759)))) (.fork (.fork (leaf 7600770206283894702214) (leaf 7600842271574514024582)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))))) (.fork (.fork (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)) (.fork (leaf 7674638256168252850316) (.fork (leaf 1204243) (leaf 85222151577731)))) (.fork (.fork (leaf 98416291111043) (.fork (leaf 85222285795459) (leaf 116008611373187))) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 7748434236364146507923)))))) (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 46731190542357) (.fork (leaf 117108257235091) (leaf 117108257235077)))) (.fork (.fork (leaf 1237015) (leaf 47830836387863)) (.fork (leaf 84023517546408279781031942) (.fork (leaf 100615582834835) (leaf 100615985504407))))) (.fork (.fork (.fork (leaf 118209782161559) (leaf 100615985488019)) (.fork (leaf 118209782210711) (.fork (leaf 7895918115861830975622) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (leaf 6789122479188201341064) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)))))))
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7969822190145161576584) (leaf 1269787)) (.fork (leaf 17044376608787) (.fork (leaf 32437673631771) (leaf 50029859676187)))) (.fork (.fork (leaf 32437539397651) (leaf 50031738724379)) (.fork (leaf 32437673615379) (.fork (leaf 50031738740763) (leaf 102815008776339))))) (.fork (.fork (.fork (leaf 120409073901723) (leaf 8043492070650799079562)) (.fork (leaf 51129237069845) (.fork (leaf 51129237069837) (leaf 51131384569883)))) (.fork (.fork (leaf 85837127663781805736280084) (.fork (leaf 85837127663781805736280076) (leaf 85837127663781805736230924))) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 86441664369572614550798358)))))) (.fork (.fork (.fork (.fork (leaf 86441664369572614550798350) (leaf 122606352326811)) (.fork (leaf 122606218076311) (.fork (leaf 122606218076303) (leaf 7010483411371519295630)))) (.fork (.fork (leaf 8191210140077751713934) (leaf 1318945)) (.fork (leaf 35736342749213) (.fork (leaf 35736342749209) (leaf 53330676293663))))) (.fork (.fork (.fork (leaf 18143888220177) (leaf 35736342732825)) (.fork (leaf 53330676293661) (.fork (leaf 53330676293657) (leaf 53330676293649)))) (.fork (.fork (leaf 88521357598865) (.fork (leaf 8265006124671624773784) (leaf 1335331))) (.fork (leaf 23641983311875) (.fork (leaf 23642117529603) (leaf 98417364983939)))))))
def trieLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 94019452690563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 8338730055520019054755) (leaf 1351717)))) (.fork (.fork (leaf 55528088969251) (leaf 55528088969221)) (.fork (leaf 125905692565667) (.fork (leaf 125905692565637) (leaf 8412526037914533249156))))) (.fork (.fork (.fork (leaf 1368103) (leaf 25841275035683)) (.fork (leaf 56628003282983) (.fork (leaf 88858040197222780681601030) (leaf 88859811120685952352403462)))) (.fork (.fork (leaf 100617059360931) (.fork (leaf 127005875298467) (leaf 127005875364007))) (.fork (leaf 8486285992611741450374) (.fork (leaf 57728185999399) (leaf 89462576903014139050622984)))))) (.fork (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 1400875)))) (.fork (.fork (leaf 32438747488291) (leaf 58827831894059)) (.fork (leaf 58827831861283) (.fork (leaf 90068884478223274941366282) (leaf 96218878664867))))) (.fork (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 102815948431523) (.fork (leaf 129205167038635) (leaf 103915728511147)))) (.fork (.fork (leaf 103915460059301) (.fork (leaf 103915460059277) (leaf 130304812884139))) (.fork (leaf 8707655931444491223180) (.fork (leaf 8707709974640019669132) (leaf 1433647)))))))
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 25841409253391) (leaf 61026049810447)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957943850287122169870) (leaf 131403519221927)))) (.fork (.fork (leaf 131403384971431) (leaf 8781505959783715651750)) (.fork (leaf 8781505959783715651726) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750))))) (.fork (.fork (.fork (leaf 1450033) (leaf 35737416622121)) (.fork (leaf 62125695688745) (.fork (leaf 62126769446959) (leaf 62126769446953)))) (.fork (.fork (leaf 62125695639569) (.fork (leaf 62126769446929) (leaf 97318524526737))) (.fork (leaf 1466419) (.fork (leaf 63225878437923) (leaf 63225878437907)))))) (.fork (.fork (.fork (.fork (leaf 92484965266054652776169490) (leaf 133603213631667)) (.fork (leaf 133602945163427) (.fork (leaf 133602945163411) (leaf 1499191)))) (.fork (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)) (.fork (leaf 9076653869361651925142) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838))))) (.fork (.fork (.fork (leaf 9076653868811560468630) (leaf 1515577)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (leaf 136901614297241) (.fork (leaf 9150449853405299277976) (leaf 32439015923739))) (.fork (leaf 94902964506261946789871642) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)))))))
def trieLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562)) (.fork (leaf 9224227824150620029098) (.fork (leaf 9224227824150620029082) (leaf 9224218816401005428890)))) (.fork (.fork (leaf 9224227823600260169882) (leaf 1548349)) (.fork (leaf 35738222026781) (.fork (leaf 68723839311931) (leaf 68723570860061))))) (.fork (.fork (.fork (leaf 68723839311901) (leaf 139100906021037)) (.fork (leaf 9298023808193998979228) (.fork (leaf 1564735) (leaf 35738356244527)))) (.fork (.fork (leaf 35738356244511) (.fork (leaf 69823350956091) (leaf 35738356146207))) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 69823216705583)))))) (.fork (.fork (.fork (.fork (leaf 69823216705567) (leaf 69823216607263)) (.fork (leaf 105015911309487) (.fork (leaf 105015911309471) (leaf 140200551866551)))) (.fork (.fork (leaf 105015911243935) (leaf 140200551866527)) (.fork (leaf 105015642808479) (.fork (leaf 140200551833775) (leaf 140200551833759))))) (.fork (.fork (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)) (.fork (leaf 96718788228421268288241696) (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704)))) (.fork (.fork (leaf 96718788228420168508112928) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 117111747289221)))))))
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125908377182341) (leaf 8412634141899923931268)) (.fork (leaf 70) (.fork (leaf 198) (leaf 807167736395659413314345648134)))) (.fork (.fork (leaf 15503794375) (leaf 15503909063)) (.fork (leaf 69521130762156212991049862) (.fork (leaf 1646665) (leaf 44535120453701))))) (.fork (.fork (.fork (leaf 48933703852103) (leaf 48933166964745)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 128106595147973) (leaf 114912455614601)))) (.fork (.fork (leaf 8560262142083443753096) (.fork (leaf 74) (leaf 202))) (.fork (leaf 817072465783336024931681452042) (.fork (leaf 14698520779) (leaf 13758980235)))))) (.fork (.fork (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (.fork (leaf 70730204155725631133859978) (leaf 1679437)))) (.fork (.fork (leaf 44535388921925) (leaf 44535388921869)) (.fork (leaf 59929625469003) (.fork (leaf 59928551710733) (leaf 121509793849541))))) (.fork (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 43435743043599) (.fork (leaf 1712209) (leaf 62128917192781)))) (.fork (.fork (leaf 62128917192777) (.fork (leaf 62128917192721) (leaf 101553310987325458780586000))) (.fork (leaf 8855446076609906966728) (.fork (leaf 63227757764691) (leaf 63228026200147)))))))
def trieLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974726248130400518164) (leaf 9003002018649834406084)) (.fork (leaf 9003002018649834406036) (.fork (leaf 9002984002601856041108) (leaf 48934106587207))))) (.fork (.fork (.fork (leaf 52232775721031) (leaf 122609976631495)) (.fork (leaf 118211661586583) (.fork (leaf 122609976533143) (leaf 135804116066455)))) (.fork (.fork (leaf 9076798002144061571222) (.fork (leaf 1777753) (leaf 53332287348821))) (.fork (leaf 66526963769431) (.fork (leaf 53332287332425) (leaf 66526963769429)))))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 66526963769417)) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 103972048137830297584173128)))) (.fork (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136903762043033))) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649))))) (.fork (.fork (.fork (leaf 136903761928345) (leaf 1794139)) (.fork (leaf 52233044189259) (.fork (leaf 51133398212635) (leaf 122610379350219)))) (.fork (.fork (leaf 121510733373595) (.fork (leaf 122610245066955) (leaf 122610245001371))) (.fork (leaf 120410684874907) (.fork (leaf 9224371956933029675162) (leaf 1810525)))))))
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53332555816989) (leaf 68725718605909)) (.fork (leaf 68725718605853) (.fork (leaf 68725987057749) (leaf 53332555767837)))) (.fork (.fork (leaf 53332555702301) (leaf 68725987057693)) (.fork (leaf 68725718556701) (.fork (leaf 139103053766869) (leaf 139103053717709))))) (.fork (.fork (.fork (leaf 9298167940976811278492) (leaf 1826911)) (.fork (leaf 69825498701915) (.fork (leaf 69825498701911) (leaf 69825498701855)))) (.fork (.fork (leaf 69825364418591) (.fork (leaf 105785658228184424664186958) (leaf 105784551419033653416149022))) (.fork (leaf 105785658223678075989245982) (.fork (leaf 140202699612319) (leaf 140202699579551)))))) (.fork (.fork (.fork (.fork (leaf 8265145767599913156766) (leaf 53332690051161)) (.fork (leaf 53332690051153) (.fork (leaf 53332690051105) (leaf 106390194929471084095537184)))) (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929469984315408416)) (.fork (leaf 63229100073059) (.fork (leaf 133606166798563) (leaf 133606435234019))))) (.fork (.fork (.fork (leaf 133606032564387) (leaf 133606435217571)) (.fork (leaf 8634112179769926238370) (.fork (leaf 1876069) (leaf 107598678076773038304280612)))) (.fork (.fork (leaf 9003074085041039229124) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236))) (.fork (leaf 9003074083391570215076) (.fork (leaf 9003074085041038983332) (leaf 1892455)))))))
def trieRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 108203214782563847118798886) (leaf 128108608413863)) (.fork (leaf 131407143526599) (.fork (leaf 127008828350631) (leaf 135805726941383)))) (.fork (.fork (leaf 131407143297191) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (.fork (leaf 62129454243881) (leaf 66528037642341))))) (.fork (.fork (.fork (leaf 62129454227497) (leaf 66527500738601)) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 136904835916005)))) (.fork (.fork (leaf 136904835899593) (.fork (leaf 8855486620552901755048) (leaf 1925227))) (.fork (leaf 59930565173323) (.fork (leaf 59930564976683) (leaf 61030076604459)))))) (.fork (.fork (.fork (.fork (leaf 109412288176133265261609002) (leaf 131407411962059)) (.fork (leaf 131407411765419) (.fork (leaf 129207851638955) (leaf 9224444023324234498218)))) (.fork (.fork (leaf 1941613) (leaf 62129722712165)) (.fork (leaf 68727060930667) (.fork (leaf 68727060930661) (leaf 62129722662989))))) (.fork (.fork (.fork (leaf 68727060930637) (leaf 110016824868412175078228012)) (.fork (leaf 132507057873069) (.fork (leaf 130307900350637) (leaf 139104127639725)))) (.fork (.fork (leaf 132507057627309) (.fork (leaf 139104127590573) (leaf 130307497500845))) (.fork (leaf 139104127393965) (.fork (leaf 9298240007368016167116) (leaf 1957999)))))))
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69826572574827) (leaf 62129856929839)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897071) (leaf 69826572574767)))) (.fork (.fork (leaf 140203773485231) (leaf 140203773452463)) (.fork (leaf 9372026984762366017742) (.fork (leaf 8855513644349823500462) (leaf 1974385))))) (.fork (.fork (.fork (leaf 62129856946257) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 141303419363565) (.fork (leaf 114) (leaf 242))) (.fork (leaf 7986913395) (.fork (leaf 8255348851) (leaf 7852679267)))))) (.fork (.fork (.fork (.fork (leaf 7852679251) (leaf 7852679219)) (.fork (leaf 8255365235) (.fork (leaf 7986896979) (leaf 7986896947)))) (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 8255332403) (.fork (leaf 7718330419) (leaf 916112505662633731795905560626))))) (.fork (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (.fork (leaf 16577880291) (leaf 16577880275)))) (.fork (.fork (leaf 16577880243) (.fork (leaf 16846315731) (leaf 16846315699))) (.fork (leaf 16309313747) (.fork (leaf 16309313715) (leaf 16309182643)))))))
def trieRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 75566940623010503428030642) (leaf 68727597867123)) (.fork (leaf 66528306159717) (.fork (leaf 66528306159701) (leaf 68727329415269)))) (.fork (.fork (leaf 68727329415253) (leaf 64329148571733)) (.fork (leaf 112434676557187076642734132) (.fork (leaf 139104933028083) (leaf 136905641320677))))) (.fork (.fork (.fork (leaf 136905641320661) (leaf 139104664576229)) (.fork (leaf 139104664576213) (.fork (leaf 134706483732693) (leaf 69827109511283)))) (.fork (.fork (leaf 66528440377447) (.fork (leaf 69826975260775) (leaf 69826975260759))) (.fork (leaf 140204444672243) (.fork (leaf 136905775538359) (leaf 140204310421687)))))) (.fork (.fork (.fork (.fork (leaf 135805995376823) (leaf 135805995245751)) (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 141303956283577) (.fork (leaf 141303956185305) (leaf 141303956185273))))) (.fork (.fork (.fork (leaf 141303956054201) (leaf 9187586568371679461560)) (.fork (leaf 69827377979507) (.fork (leaf 68727732068411) (leaf 69827243696235)))) (.fork (.fork (leaf 69827243696219) (.fork (leaf 69827243696187) (leaf 67627683504187))) (.fork (leaf 67627683373115) (.fork (leaf 140204713140467) (leaf 139105067229419)))))))
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 140204578857195) (.fork (leaf 140204578857179) (leaf 140204578857147)))) (.fork (.fork (leaf 138005018665147) (leaf 138005018534075)) (.fork (leaf 2072701) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700))))) (.fork (.fork (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 141304224719085) (leaf 9335178535360133824700)))) (.fork (.fork (leaf 2089087) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966))) (.fork (leaf 115457138711704186634616894) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)))))) (.fork (.fork (.fork (.fork (leaf 141304358756543) (leaf 9408965512754617893054)) (.fork (leaf 2105473) (.fork (leaf 70927023841377) (leaf 70927023808577)))) (.fork (.fork (leaf 70927023743073) (leaf 70927023743041)) (.fork (leaf 70927023611969) (.fork (leaf 70926889525345) (leaf 70926889525313))))) (.fork (.fork (.fork (leaf 70926889394241) (leaf 70926621089857)) (.fork (leaf 70926620958785) (.fork (leaf 70926084087873) (leaf 141304359002361)))) (.fork (.fork (leaf 141304359002353) (.fork (leaf 141304224751857) (leaf 9482770506746634698944))) (.fork (leaf 9482770504547611443392) (.fork (leaf 9482761497348356702400) (leaf 3187075)))))))
def trieRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3195139) (leaf 3227907)) (.fork (leaf 3252619) (.fork (leaf 3260675) (leaf 3285391)))) (.fork (.fork (leaf 3326211) (leaf 3350935)) (.fork (leaf 3416479) (.fork (leaf 3449251) (leaf 3482023))))) (.fork (.fork (.fork (leaf 3547567) (leaf 3178765)) (.fork (leaf 3211535) (.fork (leaf 3244303) (leaf 3326223)))) (.fork (.fork (leaf 3457297) (.fork (leaf 3162391) (leaf 3227927))) (.fork (leaf 3277079) (.fork (leaf 3424537) (leaf 3391773)))))) (.fork (.fork (.fork (.fork (leaf 3359007) (leaf 3522847)) (.fork (leaf 3227943) (.fork (leaf 3326247) (leaf 3424553)))) (.fork (.fork (leaf 3195179) (leaf 3244331)) (.fork (leaf 3326251) (.fork (leaf 3359023) (leaf 3457327))))) (.fork (.fork (.fork (leaf 3277107) (leaf 3359035)) (.fork (leaf 3350935) (.fork (leaf 3375425) (leaf 3408193)))) (.fork (.fork (leaf 3440961) (.fork (leaf 3473729) (leaf 3506497))) (.fork (leaf 3522881) (.fork (leaf 3547567) (leaf 3211591)))))))
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3227975) (leaf 3260743)) (.fork (leaf 3342663) (.fork (leaf 3490121) (leaf 3162443)))) (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3342667) (.fork (leaf 3211601) (leaf 3391829))))) (.fork (.fork (.fork (leaf 3424597) (leaf 3227993)) (.fork (leaf 3211615) (.fork (leaf 3244383) (leaf 3277151)))) (.fork (.fork (leaf 3342687) (.fork (leaf 3440993) (leaf 3473761))) (.fork (leaf 3490145) (.fork (leaf 3514795) (leaf 3391845)))))) (.fork (.fork (.fork (.fork (leaf 3457383) (leaf 3539303)) (.fork (leaf 3457387) (.fork (leaf 3178861) (leaf 3285391)))) (.fork (.fork (leaf 3375473) (leaf 3408241)) (.fork (leaf 3457393) (.fork (leaf 3482023) (leaf 3539313))))) (.fork (.fork (.fork (leaf 3391859) (leaf 3342709)) (.fork (leaf 3252619) (.fork (leaf 3424633) (leaf 3449251)))) (.fork (.fork (leaf 3539321) (.fork (leaf 3187075) (leaf 3219847))) (.fork (leaf 3391869) (.fork (leaf 3416479) (leaf 3441021)))))))
def trieRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (.fork (leaf 3359103) (leaf 3383707)))) (.fork (.fork (leaf 3408255) (leaf 3473791)) (.fork (leaf 3506559) (.fork (leaf 3539327) (leaf 67))))) (.fork (.fork (.fork (leaf 195) (leaf 12080021511)) (.fork (leaf 12080701492) (.fork (leaf 17046757502) (leaf 12080021515)))) (.fork (.fork (leaf 12080734260) (.fork (leaf 92368640737296) (leaf 98965710602256))) (.fork (leaf 98966247473176) (.fork (leaf 123155503644696) (leaf 95668115193886)))))) (.fork (.fork (.fork (.fork (leaf 98966650126366) (leaf 123155906297886)) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 102265856147496)))) (.fork (.fork (leaf 125355600674856) (.fork (leaf 136350717116456) (leaf 98967589650476))) (.fork (leaf 98967723868206) (.fork (leaf 102266661453876) (leaf 12080242740))))) (.fork (.fork (.fork (leaf 13893009460) (leaf 116560312827956)) (.fork (leaf 123157382692916) (.fork (leaf 125356405981236) (leaf 136351522422836)))) (.fork (.fork (leaf 138550545711156) (.fork (leaf 139650057355316) (leaf 123159530176596))) (.fork (leaf 138553498501216) (.fork (leaf 139653010145376) (leaf 136354743648356)))))))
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
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.sepC 1 (by decide)),⟨(m.upC 1 0 [0, 3, 9] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩,⟨⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 0 [1, 11, 19] (by decide)),⟨(m.upC 3 0 [1, 11, 35] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩,⟨(m.sepC 5 (by decide)),⟨(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 21, 37] (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),⟨(m.sepC 8 (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 1 [9, 0, 24] (by decide)),⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩⟩,⟨(m.upC 8 1 [12, 0, 24] (by decide)),⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 41] (by decide)),⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩,⟨⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩,⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [14, 26, 42] (by decide)),⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [13, 14, 8] (by decide)),⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 14, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩,⟨(m.upC 12 0 [14, 8, 28] (by decide)),⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩,⟨(m.upC 13 0 [12, 9, 45] (by decide)),⟨(m.upC 13 0 [12, 5, 45] (by decide)),(m.upC 13 0 [12, 29, 45] (by decide))⟩⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩,⟨(m.sepC 14 (by decide)),⟨(m.upC 14 0 [12, 10, 6] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 46] (by decide)),⟨(m.upC 14 1 [12, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩,⟨(m.upC 15 0 [14, 13, 31] (by decide)),⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [13, 31, 47] (by decide)),⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),⟨(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩⟩,⟨(m.upC 16 0 [17, 20, 0] (by decide)),⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 1 [17, 24, 0] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [20, 0, 48] (by decide)),⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [19, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 49] (by decide)),⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 22] (by decide))⟩,⟨(m.upC 18 0 [19, 22, 50] (by decide)),⟨(m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 1 [16, 22, 26] (by decide)),⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩,⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),⟨(m.upC 19 0 [18, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩⟩,⟨⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩,⟨(m.upC 20 0 [16, 28, 52] (by decide)),⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 28] (by decide)),⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 21 1 [20, 23, 29] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [20, 17, 29] (by decide)),⟨(m.upC 21 1 [20, 29, 5] (by decide)),(m.upC 21 1 [20, 29, 53] (by decide))⟩⟩,⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLR :=
  ⟨linkRootsLLRL m,linkRootsLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLL {f : Assignment} (m : Model f) : Replay.Claims f trieLL :=
  ⟨linkRootsLLL m,linkRootsLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 22 0 [20, 18, 6] (by decide)),(m.upC 22 0 [20, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 18, 54] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 19, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 55] (by decide)),⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [19, 31, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [19, 7, 55] (by decide)),⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩⟩,⟨(m.sepC 24 (by decide)),⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 24 0 [25, 26, 28, 16, 8] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 16, 56] (by decide)),⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.sepC 26 (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [31, 19, 11] (by decide)),⟨(m.upC 27 0 [31, 19, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [26, 11, 59] (by decide)),⟨(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide)),(m.upC 28 0 [24, 20, 12] (by decide))⟩⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩,⟨(m.upC 29 0 [28, 31, 13] (by decide)),⟨(m.upC 29 0 [28, 31, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [31, 13, 61] (by decide)),(m.upC 29 1 [28, 21, 61] (by decide))⟩,⟨(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide)),⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [31, 28, 14] (by decide)),⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩⟩,⟨(m.upC 30 0 [31, 22, 62] (by decide)),⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 22] (by decide)),⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 14] (by decide)),⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩⟩⟩,⟨⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩,⟨(m.upC 33 1 [35, 49, 1] (by decide)),⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),⟨(m.pinC 34 1 (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 43, 3] (by decide))⟩,⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)),⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩⟩,⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 53] (by decide)),⟨(m.upC 37 0 [36, 53, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 6] (by decide)),⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 0 [35, 47, 55] (by decide)),⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.upC 42 0 [43, 40, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [40, 34, 10] (by decide)),⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩⟩⟩,⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 47] (by decide))⟩⟩,⟨(m.upC 43 0 [42, 47, 59] (by decide)),⟨(m.upC 43 0 [41, 47, 35] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 11] (by decide)),⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩,⟨(m.upC 43 1 [41, 35, 59] (by decide)),⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩,⟨(m.upC 44 0 [45, 46, 36] (by decide)),⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 1 [45, 36, 12] (by decide)),⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩,⟨(m.upC 44 1 [40, 36, 12] (by decide)),⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩⟩⟩⟩⟩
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
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨⟨⟨⟨⟨(m.upC 45 0 [44, 47, 13] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 61, 13] (by decide)),⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 61, 13] (by decide)),⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 44, 62] (by decide)),⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),⟨(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩,⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)),⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩,⟨(m.upC 47 0 [46, 45, 39] (by decide)),⟨(m.upC 47 0 [46, 45, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [48, 54, 34] (by decide)),⟨(m.upC 50 1 [48, 34, 18] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),⟨(m.upC 51 0 [50, 55, 19] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 19] (by decide)),⟨(m.upC 51 0 [55, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩⟩,⟨(m.upC 52 0 [53, 48, 36] (by decide)),⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩,⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 0 [52, 55, 61] (by decide)),⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 21] (by decide)),⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩,⟨(m.upC 53 1 [61, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.sepC 54 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),⟨(m.upC 54 0 [55, 50, 22] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 0 [54, 53, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨(m.upC 55 1 [54, 53, 63] (by decide)),⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩,⟨(m.upC 56 0 [57, 58] (by decide)),⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),⟨(m.upC 56 0 [48, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [58, 24] (by decide)),⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩,⟨(m.upC 56 1 [48, 40] (by decide)),⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩,⟨(m.lowC 57 0 [59, 61, 49, 41, 25] (by decide)),⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩,⟨(m.upC 58 1 [59, 56, 62] (by decide)),⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩,⟨(m.sepC 59 (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.upC 59 1 [57, 63, 27] (by decide)),⟨(m.upC 59 1 [63, 51, 43] (by decide)),(m.upC 59 1 [63, 51, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 59 1 [63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.upC 60 0 [61, 62, 56] (by decide)),⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩⟩,⟨(m.upC 60 0 [56, 44, 28] (by decide)),⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLR :=
  ⟨linkRootsRLRL m,linkRootsRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRL {f : Assignment} (m : Model f) : Replay.Claims f trieRL :=
  ⟨linkRootsRLL m,linkRootsRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩,⟨(m.sepC 61 (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),⟨(m.upC 61 1 [63, 57, 53] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.sepC 62 (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 62 1 [63, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.sepC 63 (by decide)),⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 47, 31] (by decide)),⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [61, 55, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 47, 31] (by decide)),⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.upC 63 1 [62, 61, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 1 [62, 61, 55] (by decide)),⟨(m.upC 63 1 [61, 59, 55] (by decide)),(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))⟩⟩,⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)),⟨(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide)),(m.conC 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨⟨⟨⟨⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 7 (by decide)),⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 11 (by decide)),(m.bitC 5 0 (by decide))⟩,⟨(m.bitC 6 1 (by decide)),⟨(m.bitC 6 2 (by decide)),(m.bitC 6 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 7 3 (by decide)),⟨(m.bitC 10 0 (by decide)),(m.bitC 10 2 (by decide))⟩⟩,⟨(m.bitC 10 3 (by decide)),⟨(m.bitC 11 2 (by decide)),(m.bitC 13 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 14 0 (by decide)),(m.bitC 14 5 (by decide))⟩,⟨(m.bitC 18 2 (by decide)),⟨(m.bitC 18 5 (by decide)),(m.bitC 19 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 20 1 (by decide)),(m.bitC 20 2 (by decide))⟩,⟨(m.bitC 20 5 (by decide)),⟨(m.bitC 22 0 (by decide)),(m.bitC 22 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 24 3 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.conC 5 (by decide)),⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 31 2 (by decide)),⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩⟩,⟨(m.bitC 31 5 (by decide)),⟨(m.conC 11 (by decide)),(m.bitC 34 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨⟨⟨⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),⟨(m.bitC 35 4 (by decide)),(m.bitC 36 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),⟨(m.bitC 39 1 (by decide)),(m.bitC 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 43 2 (by decide))⟩,⟨(m.bitC 46 1 (by decide)),⟨(m.bitC 46 2 (by decide)),(m.bitC 46 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 46 5 (by decide)),⟨(m.bitC 47 2 (by decide)),(m.bitC 47 3 (by decide))⟩⟩,⟨(m.bitC 47 4 (by decide)),⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 50 3 (by decide)),(m.bitC 50 5 (by decide))⟩,⟨(m.bitC 52 3 (by decide)),⟨(m.bitC 53 0 (by decide)),(m.conC 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩,⟨(m.bitC 55 3 (by decide)),⟨(m.conC 9 (by decide)),(m.bitC 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 56 1 (by decide)),(m.bitC 57 5 (by decide))⟩,⟨(m.conC 2 (by decide)),⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩⟩,⟨⟨(m.bitC 59 5 (by decide)),⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨(m.bitC 61 1 (by decide)),⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRR :=
  ⟨⟨⟨⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩⟩,⟨⟨(m.bitC 62 1 (by decide)),(m.bitC 62 3 (by decide))⟩,⟨(m.bitC 62 4 (by decide)),⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 25 0 (by decide))⟩,⟨(m.pairC 2 1 25 0 (by decide)),⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 25 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 25 0 (by decide)),⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩⟩,⟨(m.pairC 11 0 25 0 (by decide)),⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 25 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩,⟨(m.pairC 19 0 22 0 (by decide)),⟨(m.pairC 19 0 25 0 (by decide)),(m.pairC 19 0 28 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 49 0 (by decide)),⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 21 0 25 0 (by decide))⟩⟩,⟨(m.pairC 22 0 25 0 (by decide)),⟨(m.pairC 25 0 28 0 (by decide)),(m.pairC 25 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 38 1 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩,⟨(m.pairC 25 0 47 0 (by decide)),⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 25 0 61 0 (by decide)),⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩,⟨(m.pairC 47 0 61 0 (by decide)),⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,39464439811,43759407108,43759800327,46181904453641,151736094461962,327691245096971,362875617185804,362878838411277,433247582588942,340888606314513,393665164447762,340889143185427,464034445496340,393666775060501,464035519238166,94567933251607,94568470122520,393669459939353,376077810765850,499223113076763,499224186818588,62015180830,62015639583,178140481753121,195734815412258,195732665831459,459649820430373,58794086440,63089512490,178141555494958,178141553659951,239718501879856,239714204815409,486039175204914,21745864756,195736426352697,208931102887994,490439906529339,490439904563261,208932176760895,204533591281728,490441517404225,486042931925058,490440980271171,490440978436164,481642737930309,34536448719079703908422,512434432610375,508035312357449,525628572143691,239722260697164,239722258862157,244120305373262,525629647851599,525629646016592,516831405510737,33021399123,31410196564,31408623702,33021464663,31946543192,31945494617,33020809306,26576785501,65773604960,65772556385,66311000162,66310475875,66309427300,67384217701,67383169126,60941766759,60940718184,56645750889,302267762492004626020765802,274910391472235,266113224183916,266113223659629,274909317206126,274909316681839,556419732115569,547622564827250,547622564302963,556418657849460,556418657325173,538822176313462,279308438048887,266113761120376,279307900653689,279307900129402,560817778692219,547623100190844,560817239724157,543220758712446,543216463745151,274910926442625,279308974526594,279308974002307,279308972953732,270508584964229,270504289996934,560818852565127,556420268658824,556420268134537,556420267085962,560818315169931,560818314645644,560818313597069,552017925607566,552013630640271,379611858025047785011482769,25962752060549764298613802255945875,3723878398533908715133967536277,33649887875507965694103,295012731564574974149791897,25962752021863400147132925538177178,40538181798,44833149096,11543089326,129756063436981,129756062912694,411266478346423,402469311058104,402469310533817,33650536567599693697210,191337842970813,200133935993022,472847183614143,481643276636352,468448598134977,235322603573442,508035851194563,516831944216772,503637265715397,516831405248710,25962752060549764190503219527389384,2525699946428766109927489310922,110874169547,86178107596,379619974628471217820340430,110876397776,461828554846805744978694354,473913975381508598435877075,494455678061052546466844885,116243075287,2416735832577565334771339530459,461828554846805749273661661,295010370147117758516138207,113023684834,28042366043830084112612,229723062631056051436032229,102284431590,696981374102783336584288512231770890440936,696979375635865440794415236090395668844779,478750269027835068952154348,484784271504135513069195502,308304126367774272855937263,113022505200,3783299521305122794240196153585,308303240906006947791933682,470287788290532664729211124,67797605706495997883648211980384342265,301055294375075096216506621,24015571433298488652639064568369406,111948763393,102286004486,111950074119,37634727005355653271817,114095001866,102820712716,284125610047548079492993294,295012731672674566863458575,1881880445346907620353327534352,302259054529800367040696595,2466273982050450724810612576533,36749283289814641971480,302259202175839138057359642,308303240906033336071000347,696981374102783336584288512231770889916701,37192671561568915329311,302266581756288516842918176,29856974740725743986936144111046946,301058836456188620449812774,3773395991840173693417729036583,70456386216624323759461067773664432427,111946928428,115170382125,461828554846790351815905583,24177890131257704209623073411109170,30830530399284500837729454481379635,479948568225676996370370870,70452816175774495827795735522111000891,479958604479581744309408062,70457359891139638563532955323616923969,110873776450,3733781910583005487027845075267,302259497341767518455140677,301058836672297609680687430,4248764971648702732978275488071,3783299521304960605267365433674,114097164619,31073919316944844212372974356173133,696978715322273227601225813210044405649742,3723878398533908723922275438930,28558900523671824005096054492926292,22717170333583424735482398665904469,2436495720376259463445486866774,3367345621852282965716307153239,2931643918988356115240303333720,102821302617,3763492480381408725488492253531,25962752021863695313034906650448220,113021063517,3763492480381408776077034000734,33650104151658132509025,2476177510334501825987165655394,114094018915,113020539236,110873252197,305885979634683029876969832,109799772521,461828554846790343225610602,3723878399419406482655862362475,2466199027616526871086307971437,30506011840787714231125196656087406,85080896313544063617944993504364597616,305895129976429694563029362,34831632655246777520500,111949287797,361484464525216039005655418,70456386216624325530816945786311741819,696973397761173752458366480077895551160702,84415795448678549124518348053125009791,454574999821002989960434050,379620269776376397172642179,3783299521304906568672933286278,85080896283817780883480220993607143815,10304662526724178028491843487175048,696981374102783361978372380764608531009930,116241961355,2436495720376259463439580762508,302267467254038449236808078,20284846164662158320711406885867921,696981373615926245292694270235690526577042,23041728536384761322409794609123734,32321614270791040504216,459410703171527897864081818,25962752021863695313052498836492699,11330139853836081800205657275473722423553692063,2466254643221779512487256396192,2377133843235266637691430244770,278084522940494462989242787,2377115705658155273132728521124,2218658173032152656622277759397,2466258271770738336373847757222,2278072040624450910164612682151,2466254643222374047011697201577,3763492480381408751883483222443,32173968282603196322221,33945143970446965805486,31583672463447323906479,355432160788891122726408624,360275537912893099765469617,336094070185633119124132274,355439244482743809409618355,423142632912737698656752052,423142632894712303955415477,423138205676134613663027638,406213243949297436000260535,324003336069786156507730360,3763491271455481050856539722169,3961478251380684828893663269306,493256788495342665231176123,493257378863210619048628668,4278463445251997265129083441597,4040786212740095646600059818430,4209138803052015969734732485056,4209143638755366494641562390978,4248735956100614165207198208452,4129915477421837873158001594822,104430539207,105504936392,475112864947218479671546314,475123491568991181428036044,106578022861,106578547150,106580185551,484794307758040261008232913,109798986194,109799903699,282920816586820938068791764,282920816586820935921308117,282920816586820932163211734,282920816586820940216275415,282920816586820942363759064,34536232493508411920857,30255578934535570723290,34682797512225863111131,4863988760683450846,4863953572553265633,26566446318966466548196,1198451700629332496592531132907,285340734711818994744168940,388084079742198385351594477,2525695107773648276458404778478,2317670402009005334650303418863,308312981777792936201654768,302267467019816075650634226,696973397598874853089400212283006481109492,2476164203885642158507327033845,308312391481982578569744886,2476167837747515523384649093623,2436525944407211570107343933944,264782796933714012697235962,411048357058066173695496700,696981374102783355927101626065837685740029,2069153403604909313644324564816465576989182,1782847662269577926838236877311]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 355545554912804844710345037709590503533000023613592949339702730361205900545262348496738697162089093978995468104224718525424390319570195578023465936873646760767191450351166426451972872728002524469653594645566140690232042422916289639109701771891290518551909379857404828468293213080461813196181229955856607605928364305073446447922915229187619050279234660107335910313429074534254119537816176101907554288707653771376066598288928559691520213217503035067715051882804878506884526119207203047229078739081104393915604512118386141924239207176910548563502348678276378893842915624841021046985605273267535692488407796896488876925584132134845459877195769682465921750720712164872312737738747608589407672518328401888628345480503852725554264602888382457347528313362089180743104386243780911206163444786530725104686663418460468228819311816836504754498122227730202407064434836903583433911826222507454291658778354086509560525403437400279307304239639476703056829191597191323033896086950728668416468925729409855206479958116875260676806715288823511709681979910443804255777437363855742738319869409730814399329283901567071634647397605722129363305071663712938764441998305740420410910508496984797915790513685568659483014791948964332253247189116412880209619956455979127781660527249273639809789642351322823296848379680693297363963333357523459298159749731378748012956311984084059185701449482784525745043250217343978673666524920020027686632554888807036796358250310997248714183235131395696078660145370229574788188294876802260752463409066127506564364414292613188442628261165088203756674225620627520888622037233536633163490065925878086732859539212757508768256142641217092603147505240140302355115118132179300695119340811037191908159481610207822539393489396969018057988136579601012949274607584861016022206896726113799076497371775231633978957236650182784638643925406046555923143798698654155052054352044928758715797074110722846084201459923800324619711685542565724576160647967414185519413119393514470784637088715092802597058694727041713307660342577208300388073407778977489635900511382130511594733349071735439482686094413342650831672763121546507362680288787198641203861629774917377202641799895942384894150131766160965435906594716467655550390704271879569097580253003755292426850819179470955391557047585132154051217802682646327684197777020691762692721383289969989461935587764474056868972371998576651282669179445934904509096164832376840915271692389826152205690220766352822263188937753860321463404630918897298046862025049631297232764299691423427125763459258593101279441042146190299867561440163043164398251057902847061160763992756767789487342679966555572475615674783340831801418912871201848772998226072116098235330613615042799077246013738729216915397400837054614784595197294368513001214826256622398848257596195523487459422400168897469933932335190767067310098968939545537773888610669538206009333288206701570074862476856110005521179814584046345282455173067510073010171759472536965536668194757288171212118418876821604434462685779487401690453721199850545274912113753215255572851444328972237040135785818415775777071323930947038547976407399851753592206638734955800581351488547897277225374676131448814365476869234715044497754532170137381850221006146875135043996363463036015391145000859649930253850569425073826993374406783981765459731748044362456566446290705574626450531326403851926888389442976307043799217383941130728616426063884776348487223781690068724400709530571326613138130481713363163545070918286258369284824363317185131990955576551323183942611260783947090278171611777862375531151018049475967325753471477293369723372968361300413063251105470164035937328779346738911545864016864648710754661443966535656373305939834409760901653364817140423222651746255835392413241115354913702853675758292732213460936046075297610015286924437258551156789241166388362147576468585036912455822185833600341949068989395616346470402127371202593341355417194439105817664255887069542256815783260467242214251553752045112139496669182817797373684602000580254421993183098749881238492983292557639795533890674695041493978368036799294090622900898921956122080405365990464008158674767820606707752527465530532867255693956345650970023207024324467752271130712101142149121489075969559716554460004912286986926328084677982042740663417269165207336965497217426496154869011318083254514663786613764922648750378918966582160736354468014144450961371585147480048642)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [29856974723800044570495395517993472,279289906678997778231398915,2218658173474874514391306998276,27009276309303088255498,32173968282603196486155,3109852882245806566348700848654,3109858921414632362678089486863,4040787420632753455921579233809,2218658173031540118692564701716,32911838036754411622933,15173025213057470253266557074018846,34831632655242214117922,286547741313379242513240616,1372184672503469469728330842999769879417388,3109856503562993133419739550255,1361289658887129437629985902476271889814069,2218658172441244308334932791862,1285060426603059688532028858361087620944439,2416720116099134423836301365816,259947093583189105867264570,2436561009897618968197820125756,26566230119793120907841,4143813095423578691,461828407020607583086940740,2218658173032098613426749313605,3423140386208715335,2416735832577565334785567101512,261155133526676654541410890,222466703393909317098967628,152211778542599223987270755192216883790,36602447894566155883092,275661653210269060995617366,85080895838114635599865756829499789912,33059303711606328693338,36749337333015270101595,217632328424945755207799389,3763492480381156539303864472158,1355848464654430051047490965408737945850463,1881880445199243593572080456294,36306507388855183970920,361483874157348085188203113,297423794045288006176936555,244588336937372382973137612716209869421,305886127208628989461926510,31584627239762734584431,37487819466748268155506,302267762492004611255800435,168166165811068935335127462221954290300,3486308759976618446887509299837,33797732162838648164995,25962752021863400147132925269545604,4549842084271745955562990895324377148685488773,25962752079892577376412470936081030,217629079942488143663764104,33060384707474399072906,22717259512422034579756152682844813,37340732067863076672142,3763492480380742148762907873935,3783299521305122776650427077267,2931567749578026543114636858010,20284826335851861729320266833138331,290177470125147744106058396,33945143977044304171677,304682366351142062699188895,4594082886394811041,26566536406353787359908,35126834603619243168421,264782796915679820830970535,411053227052551430178738858,2951402603913293970901254083243,4209143639198070324804252406444,165508034338067274143522561617041167021,10304553583165017636569135665091246,8600633083084024112648552952435375,252582202588480234453816423091140694704,166172810535768285987940306368754324145,80427868191265308566993721445680714418,169496691514600756586147933799960253107,11463938880508502269018927886400403501011833524,124232813523199499542396869181042300533244967457466,60664682252001687756168255950697324383790985523155014730846916,307103759765233473282511557,305892915610443749014704838,12489930944306560906876874857156535253035389639,11107099728096437515142092565181158244455420619,10884048715314325628370259342148831695450280655,2337478649939951478593531974352,305886274782577213576647378,1143453312262792521811033493504168905630055892122342102,1328615239042711351140158763148775758893785,2525695107773648283055474545370,3783299521305050719057461842652,960849276335010646989219394831348487276977704111641314,37340209683300512240356,1306833179064160693308016429454718853059303,165508034357877941549547489902951273192,142243623358559039442062151224926016235,37272306354354142867972021413906551431710042624749,37634727007558166057710,2505877187107222980264029983472,299840167746955438483346161,299840169602456078488572658,31288920806856328876787,3179184777706134175465432158964,25680894418060366615286,270825949751560991858004728,308312981777786339131888378,308310915688318925056414460,2832519253416520878227651760894,23041728506157483707319558921687807,213351478877943934578174558548930466566,696981373372557189079511717144487114216200,30830500685095895032000235791356681,305895130102515095530509067,388114462911124956307288678124899919080918688211765864619040713829518284100376,46934301764024165756486276375040910713378990648155326473283945394075800350,168166652588907890326147677564469646113,305890849899371040868012834,1295943477572877831007751538554105998480165,2525699946428766116524559078183,305885979634683029877068584,3464769504380808584154913304969340786260465299879614686829931024782232,28383391779886780354286223659843482603646854129042924193742139933437367256,51629113491057069040555873591950167922368518279647647771825130,311559692649001683239496526786436921405604424473663541573049845659127346843494093231984165555883767912862475123627007]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 23004793362114476984613237499258497493137807435372439454551007555546132961891693568213132009290955396694174655487191935824947250359309941777746837502402501150817636051158001543184781052500152048899392490321033312208824501959395145687007190842390209050084374505371570266736993635182855931237072058240626010973177700237216823092709798701803171063255643674785429523092351091993346515372555124262048315773942873738863301180498028393827696957531911978076496292270471697109471791128863133078248293683482227022262498915251616201413744495359629254240791772530552286397626133012036143700967538777776338977119409503492170933350023894330658044235180006457348677762569268768401837810281690262130224061572300590114161359295390478121155028385436707025644471895463861257426173350057265303902598608011305290817101995323855841021288377428540558505159829005573151266911029171982384972498242011754786170752536148156940230508288936445095337137989780636865217232024313563250253721335482819046020790642329132767644658133874214470648445696483791280959033571998854683348422956713508977903145473542889333385559519172938675477373608157889493331880640828494811287512584882858156330983722308315328342583026826333033343029913320907576528381320988983718999816389058155971906919858093035752373043885817248067007571258783455033794758282090556017435025642291367982231255066747390621002561988047693797320184409575357573009073260609046769019193159982222898900023661915209743505904455580109816720653066059673693053110488185001925285868094986199391961675587949081796345139492707181541836985310660115772332984540439965090464224276976941841997811539595848150366066784157331018525567430645241402869256551606409345792389951984319221193148010877515051487707709898294441193314172016419704316376309930414010219108188423132774746902073375846309507926559632355267376677180317329775605752035972991917844726257196013268890118252716589457629637601560135023877909892727566576805304668728251063318186519702936865199631862264596081776737769337387385890055859776126255753827591964875655948609245679801507891594820252888744129993101070004123853318385550400565947465804062143113408488322846934170942455184814974869596489193519358363525130855574085195360595932130797170034656613406866989535510847188142303204907942164393072381225442167326503688318966176239687003354485664988919909949858385041109000654777525934924339532185887778303651003612492441419466456598803274759133533847374874542946855346793555400733370508129472445486122264427304972268191671107857290847449762001904809489731288362078400159333021936974309447793448146853337033553890265357202388541583382546651695354518295140464552072286619802129261651389270835979282957320245957597429376295844966365215379156021975382833023492565841965371202828129231071041087169368458616007359096551745567530050796071070609252487085778823292547768966987075088270835540886838341065980910498073329344151522417722803041340406044335899057366617975295748341381541958088995603668503026644930582350495784193725530246062178904250030732144671755974281940122553876497046609144690275599424445175682637372754973628225505833502164490934918547281504971906535334293584534514919247086896681775790009046630928400289637210035308558809964989309214492556425632421488544759682253694141405193611175292859433804091228237032437501246931782503830726732441237341883781494215542138644584099554429377555730070)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [422945496140238414564190562089581154987444341080314788163378648215,51628377710591225501253153388245788182484713981654679203779736,1377607923699807780424429990072978085909659,5149955419769191545709782907355670434798435970463198606756455500682405,301050571432061099081241766,24795018356958080570536,301049538324314381729174697,20203092527087496386024332124427434,29856974723800339592247008747099308,1377587983900617627572936754985289947681966,658863766750985332600962139141530840896703,9991888206370652416743050070347495869801993413,29856974723799454220641849069540551,28383391819389536994226308914980076861804975948052577911046531906414744929,3644650234838854613822638232931,3644650234838854561046080099685,980083670035276188008869594834051577025894,1328619227943643245838070093899788701013394,134471443490243762224105332146567265596027457279385,3410821637468910232445875517730087889949736541271076764853706985215471,2786641590140791792572324147391446874070027485529774448322586054093008772346975737,788485851946590975948345759307517639017093350029973075021591415006952249192597950743575447679822446663167]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 16157438434027231904256783057291150732418423205357865534985870274999151313471463614155989552344666817338723431879236830267241379779238052465226412595006202494372539713920831197364349583743598417804510339458210071411857149136737782069274025728152944190605858557833715868383381066157553763176959216788643989436725873684042520607954783796973866579142369353638092108334522601414056247755298422874930821252318132336265064484147899048697099551381631827679990570768158612872018880717533347230959066514740254668126357305396002650555444599336362486248053907331051819367071556488734685815055341714598742078893949850366352728946457455040563010564847313405078376237806835601158059201197126547606773313067066166629153344680907914658593114001585021937328425585673510036203641204768203424620589562865194094481572734365311657711134553919076198489966024253173860168006168953280498931031684415392418605901170585830631720094567576394240537725743903713136498636439704930365005731825293448959358190872622659682719310022476756139967573530393087458719932140119644938437677595058492368864745161167077958222044022499770769283791381575252594107551070256474776572428234193461865007448626519595625498705327780335871906345306363509532530248885866923876869774615245879870242080687113917026475821968096010911227126248071967766959328749353409782596776333494482588160417988896209624583779820712859488667640596364586779739104985665011816783817272109366461456062269334318783582992206017868023026109860932275129968562204472229454754827885159904722289929723578050141112926320211432110330128026064809684211571959141548506394156239015167231300292491359727430694382759078457484061571627885498880101742869247918729626400648644758227889836108218870031070438348860258317758631526563697184471320562498861150885595412814092394982207991470769462829769996036150108125957246845218078079091030821829661358488332731308966767605574862737376140344468179355200652591149535972642566912452988334591516177246098454888851903820481752349817347452841174676013728535207104176542899826882247306578434321087080263919048240366230744741513633345038192432273071134395364540249089373911373226348447726942345664892382781243024895967244766070677428233388806144821630785505538369584040371679228073847218955289668893603719512655212550015333185086586734878825505470828601736652878637330042093862662406446902495586627303010746033839777726552045264629446006892577397063219438615262212180343659846938690420528376287328260007692563459682543528587290394486827396353606955677620311217065364704547388819187249087530226504406421561541000329068823596529430974279963724382111510834070349801845989256771975745126750228817719464799883332084233365297144037162179028151508121144390843875380632133839631960425861421382288300672155471691998069539295080294468940243109316948563184151923016800)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3464769509202824340115516224945929330030926972565608060588772385789499,3109815400085126236027799639613,165508034338052766886113233477268280914,3464769507595788180212353878944363182493464895356126935889287312217720,217629965278106289374598777,1812555803146926324958976579197,73926408317960270801335313725034082077635126551810031128745722,3783299521305122741461758973697,17039772999334722879350224727990971728993457948,28383391806224696772299602976312223190986464422757392449172927210597554122,310731276336945972903548875,31569134927403390434714685779543723927520633461453115153247049493242399793739385527571541424861474214121615136630536996591615]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 8271813145448122216986157352790354611161751063017646790390246666317484477638640894540232855932683930477783406166605222116089211546455187409440325099685839805034997832123613985893780377479128480492271213407659188705585856169426353100934372431078842992760751393859232938697821263940188260526079490803061258866405791374959884828405361858276738193428300262127396679190764898895337784015645019327753654554763456388692316957640722158588456072796749979541754693053164514643136958744492542185083488316477542500815592427228042731479726411614987195583640384101545042577077835408434423328702836448649205980962426345852401487096330958444772488209607507856324765153527310507211622798238178888768156508879411322495113116358746171073135578574024755922966143179666967510075192183543415068422274822880247792821658037996143385316984125881729000258913098205982630716989177542726669196245610967267198478875867322005808249034449222854053370126707351077753162695248114600875231745633712433330625349495804432882456415014794305472133965193725138384060443995395583447812606188190450827791773104398091560321700720708922759405287128812456039229998946672424000595660608524583453642906506208976324853478994997643746178137715713168740640191131794353439221046565699741948396613072745929629160048826100604282633989668608497493493899811075575447949092431400085416571888900824890462168306913578310291730623518545003910479613917909359539448107592838702540836866409571820518766782932777923607259579041214683204144269750922935302378777880359568940850249229155719505797060895885521973513580138478048158088448245370527067724436113655740875366424275340904638637375088053852284561105531620542315731309727815768418314186244760612509064253219939644515055759993348122523964003647151039001729177238700067967038099654788436085135031858796054138868614051131997348197457933559213986928352178233663509957499402056897279140066251492501906894365060731510407666688997052741961290525298648127539344967142481101104370886306863588035549562521773412900734622041852074130407546878491479302901843831117126365062264620909511652239637269469550134956060056536592178538994830384509705749747903734845898574273390969999300749748260053562560095129212750987495565900857876735871526658384003635974501390203163321912686469348221425445779503104706508755945837882743158481830650634776859339245513608257466515786868620999275202475162648152610782740787118450968915281428794689468516370425423923985807892709625444591281699689687565635581100887291371628419350953061295484288046247989853122288217468459791908234973031948232549510243771485360675041783934689384353449347746801858385369389897920357111602463401536734718067216641965555774717934506391203949483043619143808014023085490891905223161900685020397622272929614087735744680182689060452)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [295010370147117773816502360,37339579100177643247705,270822702007711306288633947,51629088920236003743927965668856248474242810266804587399649372,3109849250008075445639591139421,3922011666748075786047642540126,3892301105805226659450063558751,33102675257948502351716419676805217,980083673118519399100934949865848626616418,980083674092193914413082402358827340208227,2426605850139807202786918917769761272425323240009570851928918209009797,25962752060549764244564007510251655,308312980876996044913449099,8028959800350995721043191734187253642077345935,696973396706349789276969820066295390443666,2466273990020326920764349257875,162184315222353895374032518914072778903,27156904261108635736218,156867484299484477055626486165603489947,9024387426292149115675112204876121785485342576423749032105,37635645818847963879610,20852842771290977060072776491047103,10170119939399917920396470145451950572379314377,3763492480381408787072150280394,3931915180125698449996263856333,682521272662714698355162773823690553868639513344776405,270825948076193338073323734,83313622510897020379477829625570142211145888340190,270825949157147413696125320,217631442692999842339887526,3464772798604902822624438188882728297194504623379694971429760134978047]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 29911811562341896223078647334958133555572374471840647683463863104098283534187299340363523813057616929338070574023876627156186482481576979977958797800835718120040892449714882937467292401082558463776279756100090936577480525235667537477781094248704141907998235544048411058687940871503997603687116518717927244987565904599732500801164421413834995312079992656196566138363118054158316173631314062082517242341011787968236819313695639626151001078973386097609440558334290684249887769231375663613945548049733561897045482136116933396189234516523361018078475446542885426785275642345412911564028754691488268672989158637513602037762274093649440126041896337071696925207870999144143990238428389491614873222397440985499256456435417184860498540625601373164489458417523330651156064034872800921461300006938411891810191576705438000739364827812615064979377665169393005423235458274563964157347831894724791274119664445934125758642117598892623999921471399403613868272294682895083146266638065797091637399426393197891203780214406144302640747305484875305547516401945503159641713932483891304569090675110358225587532485862501958595678394267498880139707402867199500039034566261083236242626068986389521425299641717105965602564599282742647568624900477321350412530779852776991919879849870038313352487431032112161527278886423248823880613668734409524809420141138484561179280549933074802228387803966152839499855036090462726523268494541532579866027850620575768683417968856549494314885679828891979181637681690482107873579148012911435201577917621286953445115879765681963346266558927884678102720651247332905905287449824109118828397705315199466423571841651506926921633678526759183982787949470517298198578372148309723721527260378478758700296717036177503331104964953965985141425103124812632045187836658855506796731139722323318563396796372386460939264003967711902915167023870468586409586508454313813961482836997345789734006887572621155081222980524211940160303290213041333600400165185009528590994097535249887600684202171443689076477769180348405123762967862250090819873528832698001952738153437692398041059836677257832061995746218284414453081274095695411401827225489996533778801271586494075293066921601948569997262009107311382262248933636724535218147665918016039301826980553487595766727052750948055124017761421298101892485896410454740314952530768635199160417879101451657564162622854954232762590619271585068384492559617813327950638156531449211046375127835976756122631119834336537645345562666258892017845531275295893105056826699683901135989871698366023567065064535384268119541517845205064789318997526042232148403735506916146086888013848901470430628592939257809641981507990160085713319003770052742316169610259978378527682983178781285807343601001473736843201624453753195180917740396208903883052198145532712983806739106959485790937894319299985118451336070512331267502107663100762106433241818574996803656159589396587543415862291797106695950315367254492253018012251347594179805259871867692893380872430811165492026)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [252571494337902819915676777259990653447,304675871025422751274801675,33650104057087244507660,9817835193142076304396682053720602,9168609895973645505203130618911260,81853548186593037870064481060550849173017295067677,3783299521305032704646066969120,270830672514492581113633615,31288920815652421901136,307093723817687866930764625,167502525319324692124102191981284432724,379619974628471217819818840,388082455365773622042762073,213349856354515998466567698872810675040,31140950614475461434211,20690147664607154918396022307560293,28383418785915008179273405716381935766782071532086244582635091875052034921,279289906697023172663286636,3109856503562993133414639049582,310731128745075759459638127,1388518230497209830032462206716756895013744,379621450331966111025306484,6302379016025868685443376639780573196547177498129109785461,37634745028553745439606,769322778442371271569328835378347788589069377389632376,6302379018583496550772456746637021653800672782526991735674,6302379014197564342084386379861537553694958952386172722043,19148377512299782606586272462281596,276870578975884460879649661,284125167181539904188717950,305886127208628989461928832,228513546407555638888897409,228513546299403277134338946,226095694732297583520521091,226095694660222397296548740,2505816735651153912537017621385,119639119877353050294051464213141003146,19148862829526913342747432380144523,1295943477572877831007308744614526026390412,25962752094399687247816815367068558,479970115536131707408882575,478761189788583469438868368,475134412329739581914749841,4040853913323791790981007416210,14604384796597057030252070629940115,939916554071118103948391357557735611235260207234620311,2416734624242149630103517404057,10304583307029900516083010196446107,1257883702847407281449993214877,33059411797997385587614,85080734083975371739830841334800849824,37634672962161467300772,301058836402119036642302885,3644649025913053013596536544166,83085918475215906520521124225817156519,17708501385885387315766406036004192115684449193,6302379021871875234766988312595312527412309576752839957419,301058836456188620181380012,3763488853161065929439658777517,36454369571821546249146,213351479175094277213506707967919954880,3109849254287756101743765593027,6302379014198724029837365624548268727032551943221122341829,2426605850140027918066688134147071206139949549705605960567401095338955,7699796410950599523878775613318016373481232774391632042956,301056475002731206907927502,301056475002658631892736978,32174923050122514111446,304675872178458608581352407,270832296386538385075477464,297423793991242603572075481,257527765808051205059517404,31437053287174132046813,20690216989249354899680421005204448,23042055352555132662802367977921505,696981374102783336584288458179772557335524,25680714168521618988007,3763492480381408793662777596905,139581435330355403043581808315937994528564604181482,244588336937365125875562251695423986667,162184396312374597518364137383662328813,308312834077754950122183663,5709671412662073766546101329695450004703845362,1355837829613103192037472345572503488961524,132938216032259360379040137936029490167,165507466361258009233949906215091444731,1328614574590972702870439013457978600332284,20284826335856732030056890752539645,310731423965038532850392062,2367224277700688978851669875711]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 210140770312330678407168623740367580253612142935639426666535808211843084113680118069446115675493964816398771145895431008194470428259954454276183730925208778747228652647916937558293578201090172263105408450254228613275594491553524478335122286712314434156792005546450231234013098680903491642221683611902687686533598366997861769284510643254094320965663068798032399949033334601544355191750028241369908768758767833978469108214852878300989359238500472945698033245576885819588860345522809693597151851793679112876152499548734124876244494956807857571258057934443658498066088674565830956041868832568541355832469250660020646297686546876514877685033652603325750310002173375371112169328287656884972314266325990395924971667878777730683741908734129534339975757875782283286788676740839949377436563183975036075536447232688190667464035634144034596162603442399033876872145980735009289194843274879977425347456301132460207349303215065148015070863757502004261975900366305178398070821777016711674014534859481350613024214282032352524087334022036903640367171335506055156202177447266312025661337076957831544069737046435529857142871966862522998808829205448622133121092276493773045663483514477127449970334012484502782112206326194897257586635841191865846354324950676900135820032058731357463375838211015971103413423984480522203616409717577015352358272368354269979823369159182944133669277511792333248086546502942227762985252297252673534827741500973634694912843995180915948135943189546648312758615662376846802100720253312078879596558712748539029370261010976171335689572200589216249652206174883550735686772733493912585913997107497587043290024513407434180237329018469537345905861919320616363926413960048359545301821965117002489602147054876953564657190038098086710570022200481345773633308852400456930116955914649313707697250685396744983810112252583606786155216189626374368713013042395887558195522543217622738299528759689331971934159127995162712878940326417912320808308236497785664004307430681491115290342099064186575874311836497173471026249370039130001217074708707743280745069244968038579041440312351552724589367322812477365153522129832007099781845684136322183877256287316559235530396042357463995484587326341920981523653441937045724363661163713778474828453521230261063130816127785227347926604170152857064314447241410333987002109669892392295771829428712960498852582617349134844386027131518022067707601431182265708496320494095988214990000150438789926906481940176437158539473606244584804312670311598099254202042116061882927141924299161405224769959324556533691859591938412868995028833947314764700043341783478540077686872827253578807534372535656625587956439587280138276605444122529389151368338745345047487779640960754993922699763898667862303563134287469058781486522929464829739470732832803363984312345468483186017547112577243390576334796400730251083136106021638719874129218744207030464440784804202338139809460053133687230377541270468756172864085273922901717610922158983699086417021967767868853113991919151374659418497870388891799210491432867134895713754127271405579903063843647420865409900987574483077600283605393437642307885017219133973042261116899882157965660725700329080644312940131598449916452220228300294704968974425996539201029878585119939461472462043920412151239813860066926338063462878520346363052500303226371652877239492412297956042266230978674823589109487536742783157024595933200098957195674618309725325512627228839837518478331627441614)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [310731128745075759459638272,310731423965038532850392067,379620269830417386161740807,208698613143656344002141713399720877066,422939670205163319306265832557174760301288362664131113737392135193,10385831787682522525606837301976095,36750094003724708781100,232513542619161864545179796315921092458580409885938368330001731989362554215660,1355837161834989979078621031772214697532654,296216534440894436491890264211355015412330647823152070423359757565,163511271291118902777370787958809566462,422945898487843479918110085088124377640700916904630766467346767181,422945898487843486495090482309238546370629129809369903702714785270,3464772800412585522772533156186513290157689437667359243132714800291326,11151712112845665258473997811795677360700530175]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 23444715681304966196748348091047371500785086854415354623777625258159934517262219764792674097888347900009675048189681106205957578500356629340453679514608097654294334740270046377042884479487386728041048146344178614198716790045243304652435902318541509019502252641672417667449803995609034891171698952866062056196693787034439615087899993935705409484024060203431080696064100095944410999906265121116705665003044145960487101735520289838511920572904185727385967868604005078387787679774946755861734993905564743325417460770066434142392066202296593139770417618657957931013511609701983931548268097955293552318561704050735924865980892558898689599361691748534443838886719331172682691767319912321186724589749588830769003274566786162010408701802074892247157692382540335351278745463999726769888111604443034421637149892675057089234469091413950474811809433962816444163220865811240707804630432295444846951123434115065799046392431242377478124607678556528940440848370827477116480688056555384192457860703944189427279045314321366588984919647409606227361999583604358038145451356516403858840502713647659198029284352223459127479311901485708079187210289876468150742383382426728264837035533418598081912332789227230201477030994753530502619040039586148266059525099264621940402526277367465605197560041820497251481983988785612196108229683581317804413435168733195910048340269530883220926332248999515678689092951972493422696811423977815396490783521638636516986043942540565590211112699987752832451738272619027044163268997782659556707092074872158894139477747401775804805541559997235515751648424414670906537818365573047898136059514870876796744942393587874976547254488331529765924845090692574760873073755778297087798243768285023063476561606332969085025004777110946417650582199669210414820848840168943265106474617378792345562863552957273391749852655373753806721983823629699640619659979397052753424765943568483918330325360410856528176922730410624903349755456162958413036352053378181166261248045625761567111542240787862317393074181550305594272557080494724637228615665395247937372623460246523442416962684130455516326022657762403719634813701003378741538446397817808024018179069573248621780533214934981586465467526369942184149159871973626715661496697661716230840654927290963398886913284811840766519782566913505244453661324698753882302180362500044595867283133090693203029140710216169779399893989075026110466019414677034032664187021720422321316036081616020887623624091816689249598464040015897151221240046395862522447126462797923482994155833564135164390280788313081200039268557561558618380339948623110781653855918791679146127597469491800534059404873994967980781546489235580858727485456723534463168279391270947816522069060281848130162632252199829766444479175149654219146855987435486772032109750699711438644807477989679150073749458244794346294082389862563368250846810846280672274200027019433001409088684378771995683084437454)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [93911471977828524361490332716771966761790117682991]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 304 s7 7680 (Replay.Compact.unpack 304 7680 1626063467260833101953550885141076267236385620062314673681125215171346186457712172413785783184535060897859517391667022292844547968426280519053092288832789633093605684397436060409115834235387365333179620426305883501221756885498919087683984261429114318299677129139609381872535822749047483770217286845769139317808032008065099935345895378542407756547986170868651632188991847738543909098887608502496571413111896290981441240276306522000947458467738083494091943916867164220946787204304249296416471424145763787084692245627870870178507639910671958372196234310830615583732666952720842836898263885857998418748309184553821162132978756491153523802584025151808425908798384278469973885430257067444532675206991614921675461329441639689908609353419953964798517110783684078331588563284341099869354104661702957493971101888554064782616130112896119192352563600734791044818683187116006168148200604355244556098616857488997201686221706066452670384973021201461257391095817628276508230611543835411215582964780230139620401990080563752031602600570709965124333219610811884679771845580243115144787830637185595757341803630817507870898116935679748454848163677320239656643449628665541018363875515019596337260673938685714864890851145527386181713756823992583294133860253248964387359264876434980475204464497499078917962856473214359999299416954589487980895653088349169898699962041275931418011437987963213361335167513551394395412217689299407786441799250578532002857651357323727899366128501405816624012139735389761685767872415652690813508506070890500492876536590439859675432079370961766939261780673674639235124087716882055238414716076460474738640188141876456815925240328535544739365389683125841887983169750197499224785669881650750058772553825751650370522743985726207034446)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337520583504381533067566164953428495056247316040384473211076608 := by
  have h := step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))) 7983
  rw [show get s8 7983 = 231584178501592337520583504381533067566164953428495056247316040384473211076608 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have bit3 : assign z 56 = true := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 22 = false := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 84 = false := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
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
  have bit10 : assign z 90 = false := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 26 = false := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178501592337520583504381533067566164953428495056247316040384473211076608 : Nat).testBit i → i=29 ∨ i=44 ∨ i=52 ∨ i=65 ∨ i=113 ∨ i=156 ∨ i=168 ∨ i=180 ∨ i=183 ∨ i=192 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337520583504381533067566164953428495056247316040384473211076608 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337520583504381533067566164953428495056247316040384473211076608 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337520583504381533067566164953428495056247316040384473211076608 : Nat).testBit i.val → i.val=29 ∨ i.val=44 ∨ i.val=52 ∨ i.val=65 ∨ i.val=113 ∨ i.val=156 ∨ i.val=168 ∨ i.val=180 ∨ i.val=183 ∨ i.val=192 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
