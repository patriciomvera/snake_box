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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 1275158531) (leaf 2348900355)))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (leaf 9866092675))) (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 10939949187)))))) (.fork (.fork (.fork (.fork (leaf 58638879653990817760051331) (leaf 1089541)) (.fork (leaf 11545476112387) (leaf 37933755179011))) (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (.fork (leaf 37935634227203) (leaf 81922811273347))))) (.fork (.fork (.fork (leaf 90718904295555) (leaf 81923079708803)) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 1105927) (.fork (leaf 39033266823171) (leaf 39033669476355)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109411004637315) (leaf 109411541508227))) (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 22541666230281) (.fork (leaf 40134926016521) (leaf 40134926082057))))) (.fork (.fork (.fork (leaf 79791760533807327459983364) (leaf 84122371432581)) (.fork (leaf 7379454313395251101828) (leaf 1138699))) (.fork (.fork (leaf 41232558546947) (leaf 41232692764675)) (.fork (leaf 41233498071043) (.fork (leaf 41234571812867) (leaf 111609893707907)))))) (.fork (.fork (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (leaf 1155085))) (.fork (.fork (leaf 42333143965709) (leaf 81000834017446539126980612)) (.fork (leaf 95117487743109) (.fork (leaf 112711552868493) (leaf 1171471))))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 81605370651179753903570950)) (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318))) (.fork (.fork (leaf 96217938927759) (leaf 7600842271574514024582)) (.fork (leaf 44532435656713) (.fork (leaf 82209907429036952849072140) (leaf 88520417992841)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 97317584773263) (leaf 97316510998665)) (.fork (leaf 97317584773261) (leaf 6493974569610265067656))) (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638256168252850316)) (.fork (leaf 7674638256168252850312) (leaf 1204243)))) (.fork (.fork (.fork (leaf 12645793161219) (leaf 14844816416771)) (.fork (leaf 14844950634499) (leaf 82814444134824463330082835))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 116008611373187) (.fork (leaf 98416693764227) (leaf 116008879808643)))))) (.fork (.fork (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 29138736029715) (leaf 29139004465171))) (.fork (.fork (leaf 46732801122323) (leaf 29139004497941)) (.fork (leaf 29138736029701) (.fork (leaf 46732801155093) (leaf 29139004465157))))) (.fork (.fork (.fork (leaf 46732801187861) (leaf 46732801122309)) (.fork (leaf 117108257235091) (leaf 117108257235077))) (.fork (.fork (leaf 6641530511650192507012) (leaf 1237015)) (.fork (leaf 17044108140563) (.fork (leaf 47830433718291) (leaf 30238650343447)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 47832447049751) (leaf 84023517438318590189256710)) (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942))) (.fork (.fork (leaf 100615582834835) (leaf 100615985504407)) (.fork (leaf 118209782161559) (.fork (leaf 100615985488019) (leaf 118209782210711))))) (.fork (.fork (.fork (leaf 7895918115861830975622) (leaf 13745439023113)) (.fork (leaf 31338296188951) (leaf 48929945346057))) (.fork (.fork (leaf 48932092846103) (leaf 48929945329673)) (.fork (leaf 48930482233353) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 119307817394327) (leaf 119309428072601))) (.fork (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)) (.fork (leaf 7969822190145161576596) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584))))) (.fork (.fork (.fork (leaf 1269787) (leaf 17044376608787)) (.fork (leaf 32437673631771) (leaf 32437539397651))) (.fork (.fork (leaf 50029725442067) (leaf 50031738724379)) (.fork (leaf 32437673615379) (.fork (leaf 50031738740763) (leaf 85232590957989897410068490)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102815008776339) (leaf 120407194820755)) (.fork (leaf 120409073901723) (leaf 120409073868947))) (.fork (.fork (leaf 8043492070650799079562) (leaf 15944730714125)) (.fork (leaf 51129237069845) (leaf 51131384569883)))) (.fork (.fork (.fork (leaf 51129505521685) (leaf 85835946946058649289785356)) (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076))) (.fork (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924)) (.fork (leaf 1302559) (.fork (leaf 52228882915351) (leaf 86440483642843358226989070)))))) (.fork (.fork (.fork (.fork (leaf 86441664234464075638292494) (leaf 86441664369572614550798358)) (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582))) (.fork (.fork (leaf 86441664369572064459407374) (leaf 122608365609119)) (.fork (leaf 122606218076311) (.fork (leaf 122606218076303) (leaf 7010483411371519295630))))) (.fork (.fork (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934))) (.fork (.fork (leaf 1318945) (leaf 35736342749213)) (.fork (leaf 53328528793629) (.fork (leaf 18144022437905) (leaf 35736342749209)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 35736342749201)) (.fork (leaf 53330676293663) (leaf 18143888220177))) (.fork (.fork (leaf 35736342732825) (leaf 35736342732817)) (.fork (leaf 53328528777233) (.fork (leaf 53330676293661) (leaf 53330676293657))))) (.fork (.fork (.fork (leaf 53330676293649) (leaf 88521357598865)) (.fork (leaf 8265006124671624773784) (leaf 8265006124671490523280))) (.fork (.fork (leaf 1335331) (leaf 23641983311875)) (.fork (leaf 23642117529603) (.fork (leaf 87650737709102135901454371) (leaf 94019452690563)))))) (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 8338730055520019054755) (leaf 1351717))) (.fork (.fork (leaf 29139809902627) (leaf 55528894275619)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))))) (.fork (.fork (.fork (leaf 55528894275589) (leaf 88255274378863047984037892)) (.fork (leaf 125905692565667) (leaf 125905692565637))) (.fork (.fork (leaf 8412526037914533249156) (leaf 1368103)) (.fork (leaf 30239321546787) (.fork (leaf 56628540153895) (leaf 88859811120685952352403462)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 100617059360931) (leaf 127005875298467)) (.fork (leaf 127005875364007) (leaf 8486285992611741450374))) (.fork (.fork (leaf 22542605918217) (leaf 26940786647049)) (.fork (leaf 57727649128485) (.fork (leaf 57727112224777) (leaf 89462576903014139050622984))))) (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347826474012186542088)) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (.fork (leaf 1400875) (leaf 32438747488291)) (.fork (leaf 58827831894059) (.fork (leaf 90068884478223274941366282) (leaf 90068884532266470469812234)))))) (.fork (.fork (.fork (.fork (leaf 96218878664867) (leaf 102816082665643)) (.fork (leaf 129204361732267) (leaf 102815948431523))) (.fork (.fork (leaf 129205167038635) (leaf 129205167055019)) (.fork (leaf 97318390292645) (.fork (leaf 103915728511147) (leaf 103915460059301))))) (.fork (.fork (.fork (leaf 103915460059277) (leaf 130304812884139)) (.fork (leaf 97318390243469) (leaf 130304007577741))) (.fork (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)) (.fork (leaf 8707655931444491223180) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8707709976289488437388) (leaf 1433647)) (.fork (leaf 26941189349415) (leaf 61026184060971))) (.fork (.fork (leaf 61026184060967) (leaf 61026184060943)) (.fork (leaf 61026049810471) (.fork (leaf 61027123585063) (leaf 91276186993368266130636814))))) (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (leaf 91277957943849737030778894))) (.fork (.fork (leaf 131403519221927) (leaf 131403384971431)) (.fork (leaf 7010555477762724118670) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)))))) (.fork (.fork (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 35737416622121) (leaf 26941189333009))) (.fork (.fork (leaf 62125695688745) (leaf 62126769446959)) (.fork (leaf 35737416572945) (.fork (leaf 62126769446953) (leaf 62125695639569))))) (.fork (.fork (.fork (leaf 62126769446929) (leaf 97318524526737)) (.fork (leaf 132503030849709) (leaf 132503030833297))) (.fork (.fork (leaf 8855301943827497287824) (leaf 1466419)) (.fork (leaf 63225610018867) (.fork (leaf 63225878454323) (leaf 63225475784739)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 63225475784723) (leaf 63225878470707)) (.fork (leaf 63225610002467) (leaf 63225878437923))) (.fork (.fork (leaf 63225878437907) (leaf 133603213631667)) (.fork (leaf 133602945163427) (leaf 133602945163411)))) (.fork (.fork (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 1499191) (leaf 93696104730989123407855654)))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 105015777091735)) (.fork (leaf 101717107859607) (leaf 7010591510958326464662))) (.fork (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)) (.fork (leaf 9076626847213796245654) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630))))) (.fork (.fork (.fork (leaf 1515577) (leaf 66524279136309)) (.fork (leaf 35737953558569) (leaf 35737953542185))) (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 31339638497305) (.fork (leaf 66524279119913) (leaf 66524279119897)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (leaf 136901614297241))) (.fork (.fork (leaf 9150449853405299277976) (leaf 1531963)) (.fork (leaf 33539064422427) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770))))) (.fork (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 94905178115550791936065562) (leaf 94905178124557991190806554))) (.fork (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)) (.fork (leaf 9224227824150620029082) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)))))) (.fork (.fork (.fork (.fork (leaf 9224227823600260169882) (leaf 1548349)) (.fork (leaf 35738222026805) (leaf 35738222026781))) (.fork (.fork (leaf 68723839311931) (leaf 33539064504349)) (.fork (leaf 68723570860085) (.fork (leaf 68723570860061) (leaf 35738221977629))))) (.fork (.fork (.fork (leaf 68723839311925) (leaf 68723839311901)) (.fork (leaf 68723570810909) (leaf 139100906021037))) (.fork (.fork (leaf 9298023808194401697948) (leaf 9298023808193998979228)) (.fork (leaf 1564735) (.fork (leaf 35738356244535) (leaf 35738356244527)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 35738356244511) (leaf 69823350956091)) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 69823216705591) (leaf 34638576082975))))) (.fork (.fork (.fork (leaf 69823216705583) (leaf 69823216705567)) (.fork (leaf 69823216672799) (leaf 69823216607263))) (.fork (.fork (leaf 105015911309487) (leaf 105015911309471)) (.fork (leaf 140200551866551) (.fork (leaf 105015911243935) (leaf 140200551866543)))))) (.fork (.fork (.fork (.fork (leaf 140200551866527) (leaf 105015642808479)) (.fork (leaf 140200551833775) (leaf 140200551833759))) (.fork (.fork (leaf 140200551768223) (leaf 9371810785588751483038)) (.fork (leaf 35738222010417) (.fork (leaf 35738222010401) (leaf 70922862567481))))) (.fork (.fork (.fork (leaf 35738221944865) (leaf 70922862567473)) (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712))) (.fork (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)) (.fork (leaf 96718788228421268019740704) (.fork (leaf 96718788228420168508112928) (leaf 1613893)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 55531042054213) (leaf 55531042086981)) (.fork (leaf 55531042021381) (leaf 97926681079912863791333380))) (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 125908377182341))))) (.fork (.fork (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)) (.fork (leaf 70) (leaf 198))) (.fork (.fork (leaf 4899528711) (leaf 5839052807)) (.fork (leaf 6912794631) (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)))))) (.fork (.fork (.fork (.fork (leaf 14430052551) (leaf 15503794375)) (.fork (leaf 13490512007) (leaf 14430101703))) (.fork (.fork (leaf 15503843527) (leaf 15503909063)) (.fork (leaf 14430036103) (.fork (leaf 15503777927) (leaf 69521130762156212991049862))))) (.fork (.fork (.fork (leaf 48933166964805) (leaf 48933703852103)) (.fork (leaf 57729796874311) (leaf 57730333745223))) (.fork (.fork (leaf 48933166964745) (leaf 128106595147973)) (.fork (leaf 128107132035271) (.fork (leaf 114912455614601) (leaf 128107668906183)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 128106595147913) (leaf 8560262142083443753096)) (.fork (leaf 74) (leaf 202))) (.fork (.fork (leaf 7181295691) (leaf 6107521035)) (.fork (leaf 817072465783336024931681452042) (leaf 13893214411)))) (.fork (.fork (.fork (leaf 14698520779) (leaf 13758980235)) (.fork (leaf 14698537163) (leaf 15772377291))) (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (.fork (leaf 1679437) (leaf 51132727140427)))))) (.fork (.fork (.fork (.fork (leaf 59928820162635) (leaf 44535388921869)) (.fork (leaf 42336231399437) (leaf 59929625469003))) (.fork (.fork (leaf 59928551710733) (leaf 100344827939109294114897932)) (.fork (leaf 121510062301387) (.fork (leaf 121509793849541) (leaf 121509793849485))))) (.fork (.fork (.fork (leaf 8707854109071898083468) (leaf 1695823)) (.fork (leaf 44535523139655) (leaf 52232104534087))) (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 114912858300615) (.fork (leaf 122609439695047) (leaf 131405532717255)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 113813078204559) (leaf 1712209)) (.fork (leaf 62128917192781) (leaf 62128917192777))) (.fork (.fork (leaf 62128917192721) (leaf 101553310987325458780586000)) (.fork (leaf 114912724066449) (.fork (leaf 132505178579089) (leaf 8855446076609906966728))))) (.fork (.fork (.fork (leaf 63227757764691) (leaf 63227623530515)) (.fork (leaf 133605092925651) (leaf 133605361361107))) (.fork (.fork (leaf 133604958691475) (leaf 133605361344659)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974726246480931749908)))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400518164) (leaf 121510330785989)) (.fork (leaf 121510599237829) (leaf 121510330671253))) (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092))))) (.fork (.fork (.fork (leaf 9003002018649834291348) (leaf 1761367)) (.fork (leaf 52232775721031) (leaf 52232641372183))) (.fork (.fork (leaf 103367511432038939215151126) (leaf 122610110881991)) (.fork (leaf 119311441649815) (.fork (leaf 122609976631495) (leaf 118211661586583)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122609976533143) (leaf 135804116066455)) (.fork (leaf 9076798002144061571222) (leaf 1777753))) (.fork (.fork (leaf 53332287348821) (leaf 66526426882133)) (.fork (leaf 66526963769431) (.fork (leaf 53332287348761) (leaf 66526963769429))))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 66526426865689) (leaf 66526963769417))) (.fork (.fork (leaf 53332287234073) (leaf 66526963769369)) (.fork (leaf 66526426767385) (.fork (leaf 103971162662587912732344344) (leaf 136903762043093)))))) (.fork (.fork (.fork (.fork (leaf 119311441764505) (leaf 136903762043033)) (.fork (leaf 136903762026697) (leaf 119311307448473))) (.fork (.fork (leaf 136903762026649) (leaf 136903761928345)) (.fork (leaf 9150593986187843141784) (.fork (leaf 1794139) (leaf 52233044189259))))) (.fork (.fork (.fork (leaf 51133398212635) (leaf 52232909840411)) (.fork (leaf 122610379350219) (leaf 121510733373595))) (.fork (.fork (leaf 122610245066955) (leaf 122610245001371)) (.fork (leaf 120410684874907) (.fork (leaf 9224371956933029675162) (leaf 1810525)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68725987057755) (leaf 53332555816989)) (.fork (leaf 68725718605909) (leaf 68725718605853))) (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693))))) (.fork (.fork (.fork (leaf 68725718556701) (leaf 139103053766869)) (.fork (leaf 139103053717709) (leaf 9298167940976811344028))) (.fork (.fork (leaf 9298167940976811278492) (leaf 9298167940976408625308)) (.fork (leaf 1826911) (.fork (leaf 69825498701915) (leaf 53332690034719)))))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 69825498701855)) (.fork (leaf 69825364451359) (leaf 69825364418591))) (.fork (.fork (leaf 105785658228184424664186958) (leaf 105784551419033653416149022)) (.fork (leaf 105785658223678075989245982) (.fork (leaf 140202699612375) (leaf 122610245099679))))) (.fork (.fork (.fork (leaf 140202699612319) (leaf 140202699579551)) (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766))) (.fork (.fork (leaf 9371954918370892693662) (leaf 53332690051161)) (.fork (leaf 53332690051153) (.fork (leaf 53332690018385) (leaf 53332555800657)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53332555800609) (leaf 53332287299617)) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))) (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 63229100073059) (leaf 63228697403427)))) (.fork (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606435217571))) (.fork (.fork (leaf 8634112179769926238370) (leaf 1876069)) (.fork (leaf 57731139018789) (.fork (leaf 59930162274341) (leaf 107598678076773038304280644)))))) (.fork (.fork (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598678058756990325784612)) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))) (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (.fork (leaf 9003074085041038983332) (leaf 1892455))))) (.fork (.fork (.fork (leaf 61029942616135) (leaf 57731273252903)) (.fork (leaf 108203214782563847118798886) (leaf 131407277777095))) (.fork (.fork (leaf 128108608413863) (leaf 131407143526599)) (.fork (leaf 127008828350631) (.fork (leaf 135805726941383) (leaf 131407143297191)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 62129454243941) (leaf 66527500755045))) (.fork (.fork (leaf 66528037642343) (leaf 62129454243881)) (.fork (leaf 66527500754985) (.fork (leaf 66528037642341) (leaf 62129454227529))))) (.fork (.fork (.fork (leaf 62129454227497) (leaf 66527500738633)) (.fork (leaf 66527500738601) (leaf 66528037642313))) (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 66527500509225) (.fork (leaf 136904835916005) (leaf 136905372803303)))))) (.fork (.fork (.fork (.fork (leaf 136904835899593) (leaf 136905372803273)) (.fork (leaf 8855486620552901755048) (leaf 9150666052579047833768))) (.fork (.fork (leaf 1925227) (leaf 61030211084363)) (.fork (leaf 59930564976683) (.fork (leaf 67627415068747) (leaf 61030076604459))))) (.fork (.fork (.fork (leaf 109412288176133265261609002) (leaf 131407411962059)) (.fork (leaf 131407411765419) (leaf 129207851638955))) (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 62129722712165) (.fork (leaf 68727060930667) (leaf 68726792478821)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 68727060930637) (leaf 68726792429645))) (.fork (.fork (leaf 110016824868412175078228012) (leaf 132507057873069)) (.fork (leaf 139104127639781) (leaf 130307900350637)))) (.fork (.fork (.fork (leaf 139104127639725) (leaf 139104396091621)) (.fork (leaf 132507057823917) (leaf 139104396091565))) (.fork (.fork (leaf 132507057627309) (leaf 139104127590605)) (.fork (leaf 139104127590573) (.fork (leaf 130307497500845) (leaf 139104127393965)))))) (.fork (.fork (.fork (.fork (leaf 9298240007368016167116) (leaf 9298226494919463764140)) (.fork (leaf 1957999) (leaf 62129856929895))) (.fork (.fork (leaf 69826572574827) (leaf 62129856929839)) (.fork (leaf 69826572574823) (.fork (leaf 69826572574767) (leaf 110621361574202983892762670))))) (.fork (.fork (.fork (leaf 132507192090799) (leaf 140203907735727)) (.fork (leaf 131407411994799) (leaf 140203773485231))) (.fork (.fork (leaf 140203773452463) (leaf 9372026984762366017742)) (.fork (leaf 8855513644349823500462) (.fork (leaf 9372026984762097385646) (leaf 1974385)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129856946281) (leaf 62129856913489)) (.fork (leaf 62129856913457) (leaf 62129856716849))) (.fork (.fork (leaf 62129722695761) (leaf 62129454063665)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))))) (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 141303419363565) (leaf 141303419347177))) (.fork (.fork (leaf 141303419314353) (leaf 8892402629997261095088)) (.fork (leaf 114) (.fork (leaf 242) (leaf 7986913395)))))) (.fork (.fork (.fork (.fork (leaf 8255348851) (leaf 7852679267)) (.fork (leaf 7852679251) (leaf 7852679219))) (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (.fork (leaf 7986896947) (leaf 8255332451))))) (.fork (.fork (.fork (leaf 8255332435) (leaf 8255332403)) (.fork (leaf 7718330419) (leaf 7718199347))) (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (.fork (leaf 16443662547) (leaf 16443662515)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (leaf 16577880243))) (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (leaf 16309313747)))) (.fork (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (leaf 2007157))) (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727329415269)))))) (.fork (.fork (.fork (.fork (leaf 68727329415253) (leaf 68727329415221)) (.fork (leaf 64329148571733) (leaf 64329148571701))) (.fork (.fork (leaf 64329148440629) (leaf 139104933028083)) (.fork (leaf 136905641320677) (.fork (leaf 136905641320661) (leaf 139104664576229))))) (.fork (.fork (.fork (leaf 139104664576213) (leaf 134706483732693)) (.fork (leaf 2023543) (leaf 69827109511283))) (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 66528440377399) (.fork (leaf 69826975260775) (leaf 69826975260759)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69826975260727) (leaf 140204444672243)) (.fork (leaf 136905775538407) (leaf 136905775538391))) (.fork (.fork (leaf 136905775538359) (leaf 140204310421735)) (.fork (leaf 140204310421719) (.fork (leaf 140204310421687) (leaf 135805995376823))))) (.fork (.fork (.fork (leaf 135805995245751) (leaf 2039929)) (.fork (leaf 66528440295513) (leaf 113643749955258445950943288))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 141303956283577) (leaf 141303956185305)))))) (.fork (.fork (.fork (.fork (leaf 141303956185273) (leaf 141303956054201)) (.fork (leaf 9187586568371679461560) (leaf 2056315))) (.fork (.fork (leaf 69827377979507) (leaf 68727732068459)) (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 69827243696235))))) (.fork (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 67627683504187) (leaf 67627683373115))) (.fork (.fork (leaf 140204713140467) (leaf 139105067229419)) (.fork (leaf 139105067229403) (.fork (leaf 139105067229371) (leaf 140204578857195)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 138005018665147) (leaf 138005018534075))) (.fork (.fork (leaf 2072701) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (.fork (leaf 114852675792889672121417788) (leaf 114852675792886373586534460))))) (.fork (.fork (.fork (leaf 141304224768237) (leaf 141304224768221)) (.fork (leaf 141304224768189) (leaf 141304224719085))) (.fork (.fork (leaf 141304224719069) (leaf 141304224719037)) (.fork (leaf 141304224653533) (.fork (leaf 141304224653501) (leaf 141304224522429)))))) (.fork (.fork (.fork (.fork (leaf 9335178535360133824700) (leaf 2089087)) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966))) (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 141304358887647) (leaf 9408965512754617893054))))) (.fork (.fork (.fork (leaf 2105473) (leaf 70927023841401)) (.fork (leaf 70927023841377) (leaf 70927023841345))) (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023808577) (.fork (leaf 70927023743073) (leaf 70927023743041)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70927023611969) (leaf 70926889590897)) (.fork (leaf 70926889590881) (leaf 70926889590849))) (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 70926889394241) (.fork (leaf 70926621089889) (leaf 70926621089857))))) (.fork (.fork (.fork (leaf 70926620958785) (leaf 70926084087873)) (.fork (leaf 141304359002361) (leaf 141304359002353))) (.fork (.fork (leaf 141304358969585) (leaf 141304224751857)) (.fork (leaf 9482770506747171700960) (.fork (leaf 9482770506747171569856) (leaf 9482770506746634698944)))))) (.fork (.fork (.fork (.fork (leaf 9482770504547611443392) (leaf 9482761497348356702400)) (.fork (leaf 3162371) (leaf 3187075))) (.fork (.fork (leaf 3195139) (leaf 3227907)) (.fork (leaf 3252619) (.fork (leaf 3260675) (leaf 3285391))))) (.fork (.fork (.fork (leaf 3293443) (leaf 3318163)) (.fork (leaf 3326211) (leaf 3350935))) (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (.fork (leaf 3514795) (leaf 3547567)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3383707) (leaf 3178761)) (.fork (leaf 3178765) (leaf 3244301))) (.fork (.fork (leaf 3211535) (leaf 3244303)) (.fork (leaf 3326223) (leaf 3457297)))) (.fork (.fork (.fork (leaf 3358995) (leaf 3424531)) (.fork (leaf 3211543) (leaf 3227927))) (.fork (.fork (leaf 3277079) (leaf 3326231)) (.fork (leaf 3424537) (.fork (leaf 3490073) (leaf 3244315)))))) (.fork (.fork (.fork (.fork (leaf 3391773) (leaf 3440925)) (.fork (leaf 3490077) (leaf 3522845))) (.fork (.fork (leaf 3359007) (leaf 3473695)) (.fork (leaf 3490079) (.fork (leaf 3522847) (leaf 3359011))))) (.fork (.fork (.fork (leaf 3178789) (leaf 3326245)) (.fork (leaf 3227943) (leaf 3408169))) (.fork (.fork (leaf 3424553) (leaf 3457321)) (.fork (leaf 3244331) (.fork (leaf 3309867) (leaf 3326251)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3359023) (leaf 3457327)) (.fork (leaf 3522863) (leaf 3375413))) (.fork (.fork (leaf 3391797) (leaf 3424565)) (.fork (leaf 3473717) (.fork (leaf 3506485) (leaf 3522869))))) (.fork (.fork (.fork (leaf 3359031) (leaf 3408183)) (.fork (leaf 3424567) (leaf 3359035))) (.fork (.fork (leaf 3391803) (leaf 3440955)) (.fork (leaf 3506491) (.fork (leaf 3350935) (leaf 3375425)))))) (.fork (.fork (.fork (.fork (leaf 3408193) (leaf 3440961)) (.fork (leaf 3473729) (leaf 3506497))) (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3342661) (.fork (leaf 3162439) (leaf 3211591))))) (.fork (.fork (.fork (leaf 3227975) (leaf 3260743)) (.fork (leaf 3342663) (leaf 3162443))) (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3293515) (.fork (leaf 3342667) (leaf 3490125)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3178833) (leaf 3391829)) (.fork (leaf 3424597) (leaf 3490133))) (.fork (.fork (leaf 3539285) (leaf 3539287)) (.fork (leaf 3178841) (.fork (leaf 3342681) (leaf 3244383))))) (.fork (.fork (.fork (leaf 3277151) (leaf 3318163)) (.fork (leaf 3342687) (leaf 3375457))) (.fork (.fork (leaf 3408225) (leaf 3490145)) (.fork (leaf 3514795) (.fork (leaf 3539297) (leaf 3391845)))))) (.fork (.fork (.fork (.fork (leaf 3424613) (leaf 3457381)) (.fork (leaf 3424615) (leaf 3391851))) (.fork (.fork (leaf 3457387) (leaf 3178861)) (.fork (leaf 3309933) (.fork (leaf 3342701) (leaf 3244399))))) (.fork (.fork (.fork (leaf 3285391) (leaf 3375473)) (.fork (leaf 3408241) (leaf 3441009))) (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3539313) (.fork (leaf 3252619) (leaf 3375481)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (leaf 3473785))) (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (.fork (leaf 3375485) (leaf 3391869))))) (.fork (.fork (.fork (leaf 3416479) (leaf 3441021)) (.fork (leaf 3473789) (leaf 3506557))) (.fork (.fork (leaf 3539325) (leaf 3359103)) (.fork (leaf 3383707) (.fork (leaf 3408255) (leaf 3441023)))))) (.fork (.fork (.fork (.fork (leaf 3473791) (leaf 3506559)) (.fork (leaf 3539327) (leaf 67))) (.fork (.fork (leaf 195) (leaf 90119)) (.fork (leaf 1138695) (.fork (leaf 1105931) (leaf 10200743943))))) (.fork (.fork (.fork (leaf 10201653272) (leaf 10603446279)) (.fork (leaf 10604306462) (leaf 11274616839))) (.fork (.fork (leaf 11275395112) (leaf 11543085063)) (.fork (leaf 11543830572) (.fork (leaf 11677319175) (leaf 11678048302)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12482723847) (leaf 12483354682)) (.fork (leaf 647175) (leaf 1695751))) (.fork (.fork (leaf 1105999) (leaf 1695879)) (.fork (leaf 14227767303) (leaf 15033171975)))) (.fork (.fork (.fork (leaf 15033491552) (leaf 15301640199)) (.fork (leaf 15301927012) (leaf 16643981319))) (.fork (.fork (leaf 16644104312) (leaf 16912449543)) (.fork (leaf 16912539772) (.fork (leaf 17046683655) (leaf 17046757502)))))) (.fork (.fork (.fork (.fork (leaf 9663807499) (leaf 10200743947)) (.fork (leaf 10201686040) (leaf 10603446283))) (.fork (.fork (leaf 10604339230) (leaf 11274616843)) (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340))))) (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12482723851) (leaf 12483387450))) (.fork (.fork (leaf 647179) (leaf 1695755)) (.fork (leaf 1138767) (.fork (leaf 1695883) (leaf 14227767307)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 15301640203) (leaf 15301959780))) (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 16912449547) (.fork (leaf 16912572540) (leaf 17046683659))))) (.fork (.fork (.fork (leaf 17046790270) (leaf 92368640737296)) (.fork (leaf 94567664025616) (leaf 95667175669776))) (.fork (.fork (leaf 13892714512) (leaf 116557896908816)) (.fork (leaf 123154966773776) (.fork (leaf 136349106503696) (leaf 138548129792016)))))) (.fork (.fork (.fork (.fork (leaf 86871619387416) (leaf 92369177608216)) (.fork (leaf 94568200896536) (leaf 95667712540696))) (.fork (.fork (leaf 102264782405656) (leaf 10201194520)) (.fork (leaf 13892780056) (.fork (leaf 116558433779736) (leaf 123155503644696))))) (.fork (.fork (.fork (leaf 125354526933016) (leaf 136349643374616)) (.fork (leaf 138548666662936) (leaf 139648178307096))) (.fork (.fork (leaf 92369580261406) (leaf 94568603549726)) (.fork (leaf 95668115193886) (.fork (leaf 102265185058846) (leaf 10603847710)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 13892829214) (leaf 116558836432926)) (.fork (leaf 123155906297886) (leaf 125354929586206))) (.fork (.fork (leaf 136350046027806) (leaf 138549069316126)) (.fork (leaf 139648580960286) (.fork (leaf 94569274638376) (leaf 95668786282536))))) (.fork (.fork (.fork (leaf 102265856147496) (leaf 11274936360)) (.fork (leaf 13892911144) (leaf 116559507521576))) (.fork (.fork (leaf 123156577386536) (leaf 125355600674856)) (.fork (leaf 136350717116456) (.fork (leaf 138549740404776) (leaf 139649252048936)))))) (.fork (.fork (.fork (.fork (leaf 95669054717996) (leaf 102266124582956)) (.fork (leaf 11543371820) (leaf 13892943916))) (.fork (.fork (leaf 116559775957036) (leaf 123156845821996)) (.fork (leaf 125355869110316) (.fork (leaf 136350985551916) (leaf 138550008840236))))) (.fork (.fork (.fork (leaf 139649520484396) (leaf 102266258800686)) (.fork (leaf 11677589550) (leaf 13892960302))) (.fork (.fork (leaf 116559910174766) (leaf 123156980039726)) (.fork (leaf 125356003328046) (.fork (leaf 136351119769646) (leaf 138550143057966)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139649654702126) (leaf 12482895930)) (.fork (leaf 13893058618) (leaf 116560715481146))) (.fork (.fork (leaf 123157785346106) (leaf 125356808634426)) (.fork (leaf 136351925076026) (.fork (leaf 138550948364346) (leaf 139650460008506))))) (.fork (.fork (.fork (leaf 14227767375) (leaf 14228774996)) (.fork (leaf 15033172047) (leaf 15034081376))) (.fork (.fork (leaf 15301640271) (leaf 15302516836)) (.fork (leaf 16643981391) (.fork (leaf 16644694136) (leaf 16912449615)))))) (.fork (.fork (.fork (.fork (leaf 16913129596) (leaf 17046683727)) (.fork (leaf 17047347326) (leaf 123159530176596))) (.fork (.fork (leaf 125358553464916) (leaf 136353669906516)) (.fork (leaf 138552693194836) (.fork (leaf 139652204838996) (leaf 125359358771296))))) (.fork (.fork (.fork (leaf 136354475212896) (leaf 138553498501216)) (.fork (leaf 139653010145376) (leaf 136354743648356))) (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 4] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.upC 0 0 [4, 8] (by decide)),(m.upC 0 0 [4, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩,⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩,⟨(m.upC 1 0 [0, 3, 9] (by decide)),(m.upC 1 0 [0, 3, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.sepC 2 (by decide)),⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 0 [7, 11, 19] (by decide)),⟨(m.upC 3 0 [7, 19, 35] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.sepC 4 (by decide))⟩⟩,⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩,⟨⟨(m.upC 5 0 [7, 13, 37] (by decide)),(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 21] (by decide)),⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.upC 7 0 [3, 15, 39] (by decide)),⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.upC 7 1 [6, 3, 15] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 7 1 [6, 15, 23] (by decide)),(m.upC 7 1 [5, 3, 23] (by decide))⟩,⟨(m.upC 7 1 [5, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [10, 0, 40] (by decide)),⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 13, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 1, 25] (by decide)),⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [13, 1, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [13, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 8, 14] (by decide)),⟨(m.upC 10 0 [11, 8, 42] (by decide)),(m.upC 10 0 [11, 14, 26] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)),(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 26, 42] (by decide)),⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.upC 11 0 [10, 9, 3] (by decide))⟩,⟨(m.upC 11 0 [10, 15, 27] (by decide)),(m.upC 11 0 [10, 3, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 0 [10, 27, 43] (by decide)),(m.upC 11 0 [9, 3, 43] (by decide))⟩,⟨(m.upC 11 0 [15, 3, 43] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 15, 43] (by decide)),(m.upC 11 1 [15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 8] (by decide))⟩,⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 8, 44] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩,⟨(m.upC 12 0 [14, 8, 28] (by decide)),⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.upC 13 0 [12, 9, 5] (by decide))⟩,⟨(m.upC 13 0 [12, 9, 45] (by decide)),(m.upC 13 0 [12, 29, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 13 0 [15, 9, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [12, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 46] (by decide)),⟨(m.upC 14 1 [12, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 47] (by decide)),⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 11, 31] (by decide)),(m.upC 15 0 [13, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [13, 7, 47] (by decide)),⟨(m.upC 15 0 [13, 31, 47] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩,⟨(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide)),(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))⟩⟩,⟨⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 0 [18, 20, 0] (by decide)),⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 16 1 [18, 0, 48] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 19, 25] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 25, 1] (by decide)),⟨(m.upC 17 0 [19, 25, 49] (by decide)),(m.upC 17 0 [19, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.upC 18 0 [19, 16, 26] (by decide)),⟨(m.upC 18 0 [19, 26, 50] (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩,⟨⟨(m.upC 19 0 [18, 17, 3] (by decide)),(m.upC 19 0 [17, 23, 3] (by decide))⟩,⟨(m.upC 19 0 [17, 23, 51] (by decide)),⟨(m.upC 19 0 [17, 3, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.sepC 20 (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [22, 28, 52] (by decide)),⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 17] (by decide)),⟨(m.upC 21 1 [20, 23, 29] (by decide)),(m.upC 21 1 [20, 17, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [20, 29, 5] (by decide)),(m.upC 21 1 [20, 29, 53] (by decide))⟩,⟨(m.upC 21 1 [23, 17, 5] (by decide)),(m.upC 21 1 [23, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.upC 22 0 [23, 20, 18] (by decide)),(m.upC 22 0 [23, 20, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 0 [23, 18, 54] (by decide)),(m.upC 22 0 [23, 6, 54] (by decide))⟩,⟨(m.upC 22 0 [20, 18, 54] (by decide)),⟨(m.upC 22 0 [18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 19, 31] (by decide)),(m.upC 23 0 [22, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 19, 55] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [19, 31, 7] (by decide)),⟨(m.upC 23 0 [19, 31, 55] (by decide)),(m.upC 23 0 [19, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩⟩,⟨⟨(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [25, 26, 56] (by decide)),⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 16, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 25 0 [17, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),⟨(m.sepC 26 (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.upC 26 1 [27, 30, 10] (by decide))⟩,⟨(m.upC 26 1 [27, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 25, 59] (by decide))⟩,⟨(m.upC 27 0 [26, 31, 19] (by decide)),(m.upC 27 0 [25, 31, 19] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 31, 11] (by decide)),(m.upC 27 0 [25, 31, 59] (by decide))⟩,⟨(m.upC 27 0 [25, 19, 11] (by decide)),⟨(m.upC 27 0 [25, 19, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 27 0 [31, 19, 11] (by decide)),(m.upC 27 0 [31, 19, 59] (by decide))⟩,⟨(m.upC 27 0 [31, 11, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩⟩,⟨⟨(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩,⟨(m.upC 28 0 [29, 20, 12] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩,⟨(m.upC 29 0 [28, 31, 25] (by decide)),(m.upC 29 0 [28, 31, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 31, 61] (by decide)),(m.upC 29 0 [28, 25, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 61] (by decide)),⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.upC 29 0 [31, 25, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [31, 25, 61] (by decide)),(m.upC 29 0 [31, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [25, 13, 61] (by decide)),(m.upC 29 1 [28, 21, 61] (by decide))⟩⟩,⟨⟨(m.lowC 29 1 [28, 31, 25, 13, 61] (by decide)),(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),⟨(m.upC 30 0 [31, 28, 26] (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 26, 14] (by decide)),(m.upC 30 0 [31, 26, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 14, 62] (by decide)),⟨(m.upC 30 0 [28, 26, 62] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 62] (by decide)),⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))⟩,⟨(m.upC 31 0 [29, 27, 23] (by decide)),⟨(m.upC 31 0 [29, 27, 15] (by decide)),(m.upC 31 0 [29, 27, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 31 0 [29, 23, 15] (by decide)),(m.upC 31 0 [29, 23, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 49, 1] (by decide)),⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩,⟨⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩,⟨(m.upC 34 0 [50, 2] (by decide)),⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩,⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 2] (by decide)),⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 51] (by decide)),⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩,⟨⟨(m.upC 36 0 [38, 52] (by decide)),(m.upC 36 0 [44, 4] (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [38, 44] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 0 [36, 39, 53] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 53, 5] (by decide)),(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 45] (by decide)),⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.sepC 38 (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.upC 38 1 [39, 36, 34] (by decide)),⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 35, 7] (by decide)),⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩,⟨(m.upC 41 1 [43, 45, 33] (by decide)),(m.upC 41 1 [45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩⟩,⟨⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 47] (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 59] (by decide)),⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [35, 59, 11] (by decide)),⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [40, 36, 12] (by decide)),⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 47, 13] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 61] (by decide)),⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩,⟨(m.sepC 46 (by decide)),⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 44, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)),⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 42, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩,⟨(m.upC 47 0 [46, 45, 39] (by decide)),⟨(m.upC 47 0 [46, 43, 39] (by decide)),(m.upC 47 0 [45, 43, 39] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 47 0 [45, 43, 15] (by decide)),(m.upC 47 0 [43, 39, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩⟩,⟨⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩,⟨(m.upC 49 0 [51, 33, 17] (by decide)),⟨(m.upC 49 0 [53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩,⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [48, 34, 18] (by decide)),⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 55] (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [50, 55, 19] (by decide))⟩,⟨(m.upC 51 0 [50, 59, 19] (by decide)),⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 0 [59, 35, 19] (by decide)),⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩⟩,⟨⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 0 [53, 36, 20] (by decide)),⟨(m.upC 52 0 [54, 60, 36] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 49] (by decide)),⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩,⟨⟨(m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 21] (by decide)),⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 50] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 50, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 55 0 [54, 53, 51] (by decide)),(m.upC 55 0 [54, 51, 39] (by decide))⟩,⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.upC 55 0 [54, 39, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [53, 51, 39] (by decide)),(m.upC 55 0 [51, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 63] (by decide)),(m.upC 55 1 [53, 51, 63] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩,⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 26] (by decide)),⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩,⟨(m.upC 59 0 [58, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),⟨(m.upC 59 1 [57, 63, 27] (by decide)),(m.upC 59 1 [63, 51, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 59 1 [63, 51, 27] (by decide)),(m.upC 59 1 [63, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 44] (by decide)),⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩,⟨⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 61 1 [60, 63, 53] (by decide)),(m.upC 61 1 [60, 63, 45] (by decide))⟩,⟨(m.upC 61 1 [60, 63, 29] (by decide)),(m.upC 61 1 [63, 57, 53] (by decide))⟩⟩,⟨⟨(m.upC 61 1 [63, 57, 45] (by decide)),(m.upC 61 1 [63, 57, 29] (by decide))⟩,⟨(m.upC 61 1 [63, 53, 45] (by decide)),⟨(m.upC 61 1 [63, 53, 29] (by decide)),(m.upC 61 1 [63, 45, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),⟨(m.upC 62 1 [63, 54, 46] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 31] (by decide)),⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [61, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 47, 31] (by decide)),⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩,⟨(m.upC 63 1 [62, 61, 59] (by decide)),(m.upC 63 1 [62, 61, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [62, 59, 55] (by decide)),(m.upC 63 1 [61, 59, 55] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)),⟨(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide)),(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)),(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 0 4 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.conC 6 (by decide)),(m.bitC 3 0 (by decide))⟩,⟨(m.bitC 5 0 (by decide)),(m.bitC 5 2 (by decide))⟩⟩,⟨⟨(m.bitC 6 1 (by decide)),(m.bitC 6 2 (by decide))⟩,⟨(m.bitC 6 5 (by decide)),(m.bitC 7 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 8 0 (by decide)),(m.bitC 8 2 (by decide))⟩,⟨(m.bitC 10 1 (by decide)),(m.bitC 10 2 (by decide))⟩⟩,⟨⟨(m.bitC 10 3 (by decide)),(m.bitC 10 5 (by decide))⟩,⟨(m.bitC 11 2 (by decide)),⟨(m.bitC 11 4 (by decide)),(m.bitC 12 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 13 1 (by decide)),(m.bitC 13 2 (by decide))⟩,⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩⟩,⟨⟨(m.bitC 14 0 (by decide)),(m.bitC 14 3 (by decide))⟩,⟨(m.bitC 14 4 (by decide)),⟨(m.bitC 14 5 (by decide)),(m.bitC 16 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 17 0 (by decide)),(m.bitC 17 5 (by decide))⟩,⟨(m.bitC 18 2 (by decide)),(m.bitC 19 1 (by decide))⟩⟩,⟨⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩,⟨(m.bitC 20 2 (by decide)),⟨(m.bitC 20 4 (by decide)),(m.bitC 20 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 22 0 (by decide)),(m.bitC 22 3 (by decide))⟩,⟨(m.bitC 22 5 (by decide)),(m.bitC 25 0 (by decide))⟩⟩,⟨⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩,⟨(m.bitC 25 3 (by decide)),⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩,⟨(m.bitC 26 2 (by decide)),(m.bitC 28 0 (by decide))⟩⟩,⟨⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩,⟨(m.bitC 28 4 (by decide)),⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩,⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩⟩,⟨⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 5 (by decide)),⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩⟩,⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 4 (by decide)),⟨(m.bitC 36 5 (by decide)),(m.bitC 37 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 39 0 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩⟩,⟨⟨(m.bitC 41 5 (by decide)),(m.bitC 42 5 (by decide))⟩,⟨(m.bitC 43 0 (by decide)),⟨(m.bitC 43 5 (by decide)),(m.bitC 46 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 46 3 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 46 5 (by decide)),(m.bitC 47 0 (by decide))⟩⟩,⟨⟨(m.bitC 47 1 (by decide)),(m.bitC 47 4 (by decide))⟩,⟨(m.conC 10 (by decide)),⟨(m.bitC 47 5 (by decide)),(m.bitC 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩,⟨(m.bitC 50 2 (by decide)),(m.bitC 52 1 (by decide))⟩⟩,⟨⟨(m.bitC 52 3 (by decide)),(m.bitC 53 0 (by decide))⟩,⟨(m.bitC 53 4 (by decide)),⟨(m.bitC 53 5 (by decide)),(m.bitC 54 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 3 (by decide)),(m.bitC 55 0 (by decide))⟩,⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩,⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 55 5 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩,⟨⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩,⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩⟩,⟨⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩,⟨(m.conC 6 (by decide)),⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 62 3 (by decide)),(m.bitC 62 4 (by decide))⟩,⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩,⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 0 (by decide))⟩,⟨(m.pairC 2 0 4 1 (by decide)),⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩,⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 19 0 (by decide)),(m.pairC 2 0 21 0 (by decide))⟩,⟨(m.pairC 2 1 21 0 (by decide)),⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 28 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩,⟨(m.pairC 2 0 38 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩,⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩,⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩,⟨(m.pairC 2 1 61 0 (by decide)),⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩,⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 19 0 (by decide))⟩,⟨(m.pairC 4 1 19 0 (by decide)),⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩,⟨(m.pairC 4 0 28 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 38 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩,⟨(m.pairC 4 1 38 0 (by decide)),⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩,⟨(m.pairC 4 0 61 0 (by decide)),⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 19 0 (by decide))⟩,⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩,⟨(m.pairC 7 0 47 0 (by decide)),⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩,⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩,⟨(m.pairC 11 0 38 1 (by decide)),⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 19 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩,⟨(m.pairC 14 0 22 0 (by decide)),⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩,⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),⟨(m.pairC 19 0 21 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 28 0 (by decide)),(m.pairC 19 0 38 0 (by decide))⟩,⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 47 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩,⟨(m.pairC 19 0 59 0 (by decide)),⟨(m.pairC 19 0 61 0 (by decide)),(m.pairC 19 0 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 21 0 22 0 (by decide)),(m.pairC 21 0 28 0 (by decide))⟩,⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 47 0 (by decide))⟩,⟨(m.pairC 21 0 49 0 (by decide)),⟨(m.pairC 21 0 59 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 28 0 (by decide))⟩,⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩,⟨(m.pairC 22 0 49 0 (by decide)),⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 28 0 38 0 (by decide))⟩,⟨(m.pairC 28 0 38 1 (by decide)),(m.pairC 28 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 47 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩,⟨(m.pairC 28 0 59 0 (by decide)),⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩,⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩,⟨(m.pairC 38 0 59 0 (by decide)),⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩,⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩,⟨(m.pairC 41 0 61 0 (by decide)),⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,2952957953,5100507138,9395474435,5100638212,9395605509,36243148806,37316890631,39464374280,39464439817,43759407114,39464570891,43759538188,43759800333,46181904453647,151735020720144,81367350284305,151736094461970,81369497767955,151742536912916,327691245096981,362875617185814,327692318838807,362876690927640,433245435105305,362878838411290,433247582588955,50583172648990,59379265671199,59379802542112,340888606314529,340889143185442,464034445496355,393666775060516,464035519238181,94567933251622,94568470122535,376077810765864,499223113076777,499224186818602,19596021803,23354118188,27649085485,55572729903,57720213552,62015180849,53959954482,57720410163,62015377460,62015639605,57718050870,62013018167,195732667797561,195734815412282,230919187501115,230921334984764,195732665831485,512426380529726,512428528144447,459649820430400,512430675628097,512426378563650,28725186627,24427991108,398961164933269543421546566,55572860999,58794086472,55033827401,58794152010,63089512523,63086891084,34536232497912903700558,204530908565583,239715280654416,178141553659985,169343313154130,239718501879891,239714204815444,486040249208917,486039175204950,486039173369943,21745864793,25503961179,29798928477,21206896735,56109797473,59867893859,64162861157,55570829415,208931102888040,208930563919977,490440443531370,477245765029995,490439906529388,472846644777069,490439904563310,543216462696559,208932176760944,204533591281777,208931637792882,490441517404275,486042931925108,490440980271221,490440978436214,481642737930359,34536448719079703908472,244119770468473,230925091967098,525629111111803,512434432610428,525628574109821,508035312357502,543222907768959,525628572143744,244120844341377,239722258862210,270509660278915,244120305373316,525629647851653,525629646016646,516831405510791,31947657352,33021399177,31410196618,31409672331,31408623756,33021464717,31947067534,31946543247,31945494672,33020809361,33020285074,33019236499,26576785556,22281818261,66311590038,67385331863,65774129304,65773605017,65772556442,67385397403,66311000220,66310475933,66309427358,67384742047,67384217760,67383169185,60941766818,60940718243,56645750948,302267762492004626020765861,274910391472294,266113224183975,266113223659688,266113222611113,274909317206186,274909316681899,274909315633324,257312835670189,257312834621614,257308539654319,556419732115632,547622564827313,547622564303026,556418657849523,556418657325236,538822176313525,279308438048950,266113761120439,266113760596152,266113759547577,279307900653754,279307900129467,279307899080892,560817778692285,547623101239487,547623100190912,560817239724227,543220758712516,543216463745221,279309511921862,274910928015559,274910927491272,274910926442697,279308974526666,279308974002379,279308972953804,270508584964301,270504289997006,560818852565199,556420268658896,556420268134609,556420267086034,560818315170003,560818314645716,560818313597141,552017925607638,552013630640343,379611858025047785011482841,25962752060549764298613802255945947,3723878398533908715133967536349,33649887875507965694175,275657520292919820109484256,295012731564574974149791970,2525699939344351588941450088676,25962752021863400147132925538177253,27451673835331179581672,3367337155829698736959615799529,1851340786573205404646491160354512563736810,30506011840789485172599468301488363,311907879299243541086212333,23909610725211147210990,2416152816,4026765554,6174249203,10469216500,38390698230,40538181880,44833149178,3490025724,4026896638,7248122112,11543089410,37853958404,38390829318,41612054792,45907022090,120960507810059,129756600832268,116561923903757,116561923379470,129757137703183,120959970414864,129756063437073,129756062912786,411266478346515,402469311058196,402469310533909,391706724319651455163306262,31289353326164871090455,33650536567599693697304,394124871286943072905269529,33945864629959086248218,191337842970907,186939257491740,472847183614237,481643276636446,468448598135071,481642737668384,235322603573537,222127925072162,508035851194659,516831944216868,503637265715493,516831405248806,25962752060549764190503219527389480,25962752060549764262585005237047594,25962752079897299832976133247766828,101210296622,2476167837747515523381427867951,2525699946428766109927489311024,110874169649,86178107698,3050428136091370625695794991411,379619974628471217820340537,93181881081063554290827707446968378520659747344700,305892768649057683332469054,111947714879,86177911105,111947911490,102821105987,110876397892,3179170265135377921183988191557,3050432971794649084212494340422,139587144321126226558567657786004550357399794487623,3733767402735228284338795843915,20203726429766389912307142815322449,29856974723800339790458176694391122,25475964284228668315065503156441429,461828554846805744978694487,461828554846755158853521753,473913975381508598435877210,494455678061052546466845020,302263925118842132289786212,4100197654363700845708936089957,2060145022143449308805405741414,117296390357397353511685126152612004619517305622887,2198811231504886504403895882088,113021456745,116241895786,102822875499,116243075436,3733781910583041524623104545134,301056917940763964056211824,24989077512599129068293972283920753,3793203039553154290014651683186,85080409585215455019622469322819801465,461828554846805749273661819,295010370147117758516138365,85080409585223917500413821525277938046,278084965896596592349352320,3050355591687630447788254073219,3060342529211794655077981491588,85080896343200216257398988732896514440,110339330441,113023685003,102284235148,110874038669,2436495720376259463441191375246,297423793991242605182685583,28042366043830084112785,229723062631056051436032402,102284431763,3773395991840173693419877044628,696981374102783336584288512231770890441109,113021522326,110337495447,696979375635865440794415236090395668844953,66464969889521584183671066191439466909,478750269027835068952154526,484784271504135513069195680,102285480354,308304126367774272855937444,113022505381,3783299521305122794240196153766,308303240906006947791933865,470287788290532664729211307,105505984940,470277161668759962972721581,67797605706495997883648211980384342449,301058836672367999631790514,301055294375075096216506805,3070244840157428127491185906102,24015571433298488652639064568369591,461828407236833154376339896,111948763579,301056475002715806500065726,3783299521305032704646872273343,3050424501049752422387882791360,37192671763905632932290,111950074307,102284038596,3783299521305122734857978089927,82956292552,3525797111177821447951515521481,37634727005355653272010,114095002059,24015492156778941603716304036172236,284125610047548079492993486,10385831768338971542009828030419408,1881880445346907620353327534545,15416443854578416448524870759256530,101211345363,696982703330274003277621201394617241899478,302259054529800367040696791,34536232493505190302169,297430878405763610013012442,3050428136091370625695795515867,2466273982050450724810612576733,36749283289814641971680,302259202175839138057359842,308303240906033336071000547,114094805476,3733752895034952956849879781862,696981374102783336584288512231770889916904,26043228021892487421968038046601711,37192671561568915329521,696981371668389068341547113952125842887155,3763492480381408740881655828980,302266581756288516842918389,37488324078818037895674,307100217846256132972483068,304685908918637765188424190,299846662153940440688136703]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 136949910383943034660096467062542454848839867855556211927162165657286156966031205296962390916233101063188082505076517322239591070695623308615968000823310641463070126908668738331430560213557659842053334687806770931870009702667297387572000564947962815788673974065954617411384719323989719102323764658914716170001063258966375292488815237206619243864801737344070301334157974697920823597465279474107346259091573361357675400362398141230871339902283134249806884823955785222433520227160992098030540261077946222769890225654214508465381570783562743749078891936476989123013072777254857778307026928011205002555503795481233208359469029016681030284752533624070416557643592325605379621555912283049590008655881232199345168629742640601315749855216748310191152138558588132620580836612843322084206374836269819792789306999742649003327929352504059892038969164250601182401106032542911706012216324617172915427244102839083091144811521079095578614388159843479404450080240931746704307792754685319766526331680701714256548433884860171951793917657868306651741988503625975199624593327715300539652862046379938394333928600678672970281080642998338592172178109997654004393971094628094142368096979327603755012363749838468666337003147543470240659163185218046795370951238245408113767940643594084322472963065563134729766865246412463169390930967129220571027385793702718955414042530511676266327137547909843668682178752772000100542632747483374959516938027015256621280764537478069624330940034912386873779682231426130574011482800583978719682368817723111508209957452423928021677503713405991286176849435591575038434480121491660199794609724344525326725585184132633102460981025346313908266295128637380491558857796052314245016724062451658417014810500116738324801102681146402496493165485977051484986065734109186095133019598708328805079139820135410555684927398169939529041269564739123166861805035625904701578269477901382482602393453660062050022474787058601724193822945817089496732237665792347847295630707526508756006449986482716577516640186604692723550900483021716855251833857302303620021776519201363332923272480026230732468361083787003446023460481846188471393575930605563939621216324631814562908236613010175021297852648779597757275227528428087767007000304816744262799966393574376140188248583388859353540418126569512194342820651947145312943522337559209002495508674061304438424030371812327970459097729404669719110202590015988689047154178814012671082255249671253396679583782631299486883211331391414419871629662220144696078921685458434951386915514252250433715430891223091959521294654561971776575556285622226404758084222970503100962272480985313197836978811855444791139895569602108301504391382654424985454171116914709347476368069276611078035008815451427366387901617542826715293887448988107189880298496241626922271507887882625907709222280507015590295054183848418902496807717398860272762676145429558265121512440912708754258669309197884409365034276275743990836759446785209289539518410715977546113618319316798158604086813564455538879133960496660955569561368130859102139738334829230605968841841424557917798034412445282350323340879888079644609452090531683298629323003260454882797042333379333691856308521457548069294057120641964618665453369355250855730342412002307690809184134725680813954987128041561131896382275869763624832819775766248587465892427571877702976700812166443921183367113137513647450342380021126512091245464812670517921012324724331097430703469995180762082042204495328648784793417284903537608471206358685866405798914151357386705687511404655236254503579986138195038253457539879589240951683131757449421629077802362759652663377260758129135065274325674960546388623575911923497353884318304787448906160389734187364103504193780810517490492173370955948513129280730246394388891368419762002788812934795530095605930771331121864966484067535040034284003481260343469451236136606260182194695350461155771600244129256831463716922065417979274491917445366490358710949727733605776921886048794179589788269272633618385701166912312882385693687686219245914600642530629912874626982004087531965112622437069002441368497522160002219840560339900013668606701060156922896347039383337856401910525889732301323617176484997898876821244346551768011768405505667707442271679785036079869653722565081711854353785406280967915843678379837646500381716919907309217131175354812094574240482234893530307174963513690284936843375935490)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [37193104116044647141889,3525793483219698919142050632194,3793203039553154298817187156483,3723878398533908730519077163525,2357267558304590876233798455814,212693274824684535229209634859806102024,308312391481982579375968777,86177976842,4120019211105230444888229417483,301058836456188620449813005,84416119848346442007584596206913098258,92085710050098572562214394371169535223889537176086,4594126867935236637,24989077542822864908519858592584222,70456386216624323759461067773664432674,3729382946277003814,111946928681,86177124906,372358007887384040822149676,43204940494870398008804077117526118958,2050258427971232285393815507509,115170382390,94768239159,461828554846790351815905851,3367340786149004507199608328764,3050356800613450062417428124221,20203696704695090060079580173734626,24177890131257704209623073411109604,33060294708058748064504,37635916008439206875900,2416744297419720059198232466173,23041411585044945912668983036089086,769333375756620287733086348261664243779661416375423896,30992789678531565876414272769594265,30830530399284500837729454481380250,30830520495764186554687255288386459,101210493852,23041728506160582814375937506579357,30506011840789780536677421177148319,2436528362258832773967503987617,4129908215306549972306515071906,479948568225676996370371492,250275687080299874030621606,2050258427971232355771149751235,4288379048182891887777912722372,3733781910583041524623105070021,252571494288321144833046076759068283847,253234728904146755199113510391664088010,422939670572989191166949313429902701221773618773891778448678884317,70452816175774495827795735522111001568,101210690529,30551104963943676744683,114741616916614465504853168477511819004349599355892,479958604479581744309408758,70457359891139638563532955323616924665,345608538949283403034158045454051236582530680312290672425192737102498017514495]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 204788047057293583262424663174650750143313756412352169973421380944348840967606825409561861031062894192863535356711058518928492476078240213680559288754614634975203923119232916222380025412139480205143934694552769633783782597040710485004504256376284224202424072623698602401595992975233077062989131781512602365450905203074856098381492433537329275660252213798748426248077934165300680723590146991599819625436119724540964479681101073106698450176621292220449020227050792101573405660390853523565689479377656163352709149908754934071570063674772642475455790370569034194328770545223793006699226767232249078986601171289681671614427021178243404684340164661051743377166239801578938091663219446612217005275603136452916633166962998329363769440348978479463379892675946133456608682916172001737276269930817299712205830961032893197334833715914119726324063224154811378499619375837016435183040344514628778804242128791376317376595702253596877934024473243849711681892713149205913903073484671112864621025511904659384579930606186484929609109276965859532752114110249518028780377942555706463514378841363863247174031803037449752796336682250050363139114372436760443989051004885061753415853404579584610770873059700818063267351827310690290479170881799890752098645049805442536034023109529170252300639446028682021556941430625347509678265994884415543918394378846224780860283910715031200105408486768559130419297946455770577775168356211037814342094763210407590526017489563626510357239367380142553300127937844884550301172330698883724829324569697965579843804057516395406091707756819113231736093570291822851617701425521112832194986330424441216679687591510856773543182997691829328300793204464061979618443692341671826197004246260888463989214775813329224446555376590543061215143186396766965874160380871700513837711820447024164909132627618126116034598526363390774397026343198179271360105109227716041666355582953683586661666968342649982299843006997379722787008100557119363085677699093720081906426029627457851577542835333634103097085327617434107540243202895600028308232295489654788257866860273249493083013695578800159715095917845954540941808926316668849695679479297409432887458080911209192888448875714541708989969589135558825413111563619552979781529530225943930591667847545353711481008669991046600788887293169844268194096524173395748642151231997095796109284392284776315396461954881766199559675734595172377053107975224377092852578849247767450851527978147244142217530297997180929201370153699864528497850309663161148792213521364191702024386479913316754832812316574952208840049623667198218691159286149422588253566949753156053301249360551661372007046100711512123653677787055242750243391481628430495650250968318129396158376171640629334587145837443296289920860244575589816545044212016393836497646937629729172890714727152808279411465465199570188012126215400089405725933785009553894473972272573075045538141913980826456870160294057459941943490202930329592628002147014703543715370545830997745143317503277797591490431319614431135361576907967604)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [6179767398307549262795033206287245978297785088121389356050,110873777172,86177715221,696975387951878086046353748768250269406274,631607277945756658586032111525664624612420,6302292206480938059111033064324617398915086835213654725758,115168023680,604413933879797012808522119577184428496012,3733781910583005487027845076109,3773381483992360453135567295630,3119763659362643182769737045135,1938453072505124126963317885607733932201104,308312981777792938081490067,37635861965243678430357,461828407164757958756635802,302259497341767518455141531,301058836672297609680688284,4248764971648702732978275488925,30506011848043778176258149627237534,22716853402797709424417319644861600,3783299521304960605267365434530,114097165475,31073919316944844212372974356173989,115168154790,3119720129029576518541408605352,4594210436187886764,2047375332365407694500056957029573159163053,696978715322273227601225813210044405650606,691534197451419366315262964140858274223280,4120019209924494691390555952305,112544859274527242896869689685538770598695350703293,3723878398533908723922275439807,30830530399284500837703066202313920,459410555597551108461860036,28558900523671824005096054492927173,3763492480676610742045980366022,3783299521305122741453168022729,102283252938,3773352469772257303688145933515,2436495720376259463445486867660,115169989837,3773381488715303467134850045135,379621450313938518376617169,5709671416650001142840271284790201343992960212,85080734083956028483959120700346537175,295011403236850093464884526,25962752021863695313052498836362543,3050406367162404153154442237232,2505877185481621389462283130188,232516745797892726491425034122498250061098632895766476357885601715048909018511,11463955199439632746884204519046490292749243848,2050258428559816692712701466096,11463955199438496694177280591732944923819677173,422945697694219574715131340511811207869987274210103411164364838399]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1294065681662235861064244168998621387825846535706444111400572080865505814303510085883050091749126742549867085102256853287117837331222056619016466511431022322705552610061650818991841594615242917075457490467811170191200268060992290115775807527337601165787907478234229175621102637241928254192723335295519535970053176426152737187429082420853787802199592807410268637650910400792514732021573806597819963426091164490240553753583118646249750617640980455621345495593890977812057891339328044491713849829530883063677590221546364382103570849522960935002652768804074804918020136006231003431926299425867529086222883313549229561467351317209351494084710515482953513788138674688987978463595754678482738354390469252441515720921830967359928043989553794367880555113428960533924427512527196418224374822745679797032791711192606148405722292213473899956474270701997712223272924240006047214924766847291346903219249738427508471237646284360054141439582604811593099702135687992782939749536134207357382315328785229230217550550115545182898289572257412287135400871001773159158527437592909293473396823845764003873391418277910228282559913296989520954997299891532565358633388320728673639008986045666837256257712586654416975377891949720256821437761853422733980039208898434588904568609303146607033540092263038715530942938095100745839329564031745535637853738975788970992439223336270545837306661974274076169055133620419181744291014652053498111393296618230050578795532898226304886741082452753784325991299765066411546094164242954666931056451793679834341568759583665818631692570365870225809079806557704877060983645950961173162557681224633141870411702814265239790109075398897064751438244080699736469453321479838187972505444869761812276990504102724327790477328381887512099601932935090191240191344678944238055535275283435735615407147547135310598862159022867536638502181269099657408398741031474997830077127787209708953834481850984241660428395999697294377457750759796122649083091176518966193031179968585550609785929757782287334656009211345816941569274781986106552212368657541821374626695315697500232489575127076110586193197295291796844089078502464363383145707689326847334938206299401447808526934038452368736675462431871376959288813133981175492609661604207734282122604943522460069042893489507837804366895620411593518640598629984535261767288143083436809608802857978977131154464539978689144910288198275380764101335481423364857353481979651052582564280686545995963412819953777771097168807969533030777932889874365741654962209364536707900122097169619322144057985260488467649085098701654513165407344432746225074471069848650755187308806481766653470571290920725686125935207512327746188942738512366480231515677441934910282119894939329315402365341100791083142643090510464552540385857246871771524246807857044736033995500214386526340884601121976760545159900440106993835830769334205188529146691275025573988340127741268733487271646626791005480488962453036302453447643478627968888275590136728815614314261949063893911721891228539273472874577332929365)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [250275687008068527623018021,25962752060549764298616000473765500,253892933046530587658666959617190631037,102821303934,696982703330828645146361929322973008729730,6302376021042880159753821469692617538282929426117166012035,3783299521305122770042350048900,3763492480381408725488492254853,3723878398829110705295390938758,2292419178002394448254877134422637060822667,213351479155282403686396023352931915405,3763492480381300654491941312143,162184964378319173067663356096038966928,162184964378319173067609205144074098321,113021064850,86177519251,3763492480381408776077034002068,30551104963943677269658,3109852885197285618142229108379,4129879201086446822859093972637,30551249347444802000542,4209121870120538982411681273503,3050424501787622185336264857248,33650104151658132510439,232516966316748513859379246783881597097931915282734516384642933573987144210161,2476177510334501825987165656909,75640203479236324152546689020676214638635742304111,6302292206480938026441931024246311672573062360327391188850,3729382960772814710,3464721781333927433084272611914842281142035851999006076612705998772136,5149772758520177973031835314656494079114309189487077520049571646838722,232513542821376274692721554245073283469402813722386026948041525075616983848943,89162127092199145012288868488975227767465984530427,2327236463501673691934883097221194841128232081146182050880938777017716067316930559]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 2082654860133921749356523690637208730233827739621454124038472706018231174355123290288046623429716411951217178100985908210771229280745520414308429708547885666197396287720690169146061980221510909542405212397765927857222614084951711460158616922590637893874482566267801691017329229245104435444847807650629162748500297182534907380560128996220472167978232254508663705219831983872039668875412147252934402957403126852357630615997594570985201820742142548374240737367624367915768842620475566135939794625427698538412017933459234702082627988553842738315058977854429167270334090796740893226901219450042355251151091346357384698251237895594340686926254507284077498811666223107965144081707868936959283179703588509950580982221238995191551382899300193370548705201670249012893547444562350008918630465966932383907460807907954692785487684787142862953438498065266985846420505650647731352389955694470281399516287404129650086779253151206253619893955138782938099700922971237185878691783704225337628055750643549066629516735426882668235391044188926088343458371493044676026255974499269981543134818729898511260314407441578126740172017010386146130848599158856001746119663485944873625457221026033511031169590781693106217677620942418208413227748008471125089359634349862010698778648373678781871356572032322843889310445499389130028888409740213261069664480761248788220889764303616721791560387388088720743177416943235629781423046247572327656897786839963100221677386593357788310506292613373868628489371090589706891503835773321554173900489148377618408654245269814447019925131448425280584752299574435764835146870363628335569346597217735175485827742114609219584535615874051507121278173598239037208040141225441902093564697392743439954948884030209607876077497664639071116549219197292918521971117195054869555880684422950097365470105600382003749532657285908756163266733874135033444096799498127157884241970841075584997360694008997895681056324104587706245491361591381905031221568970672540366808704897873142886190364271516332830355863285577741086916451899458455820761484621504790125410862140962025813870148987565608587024162460510389632602221180902730118586710755632287487093960372395687179351934235798609153541708622617424735003309020033432777620433265264638173160003504626387163313619156519105478047809316352462413265838788955196496998696571583247621891400277146678810643058296557842205814425944483587557313187663916684916152722972782660027940963343251209550056391076258707968136780512119515074233608948134533444284064572872873531697544353681683039654767335945950670904538953657028652936355296888032472717028587022325394336945108765488838130481469582428507079295580317483103878509705115576889067318801409752635396513862211165148928278131504328485300486205040975384874133557684591567204733338339093325432880149962468264116402477511825211058454544127598982178706123814799808743360628)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [114094020630,113020541033,86176995434,110873254068,86177192117,302259202175839141010151695,51628990855487165762380835228217454072556127039281849170827571,3793203032468739777818263034164,2476107384224474260752938899765,51629137924169235831368506680947252451591483735952538418977120,305885979634683029876971873,696982702843971547809695795325185538791799,51628377755491844312612302274831975911095853707052390200285685,461828554846790343225612790,249922448552422044946299815446302038522,696967412583903376551116235834102146800124,24015403004543193405155310282775037,29856974723800044570495402229897726,3179184781248341435964895009279]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 382308488731733845201345372185569059849816554009670476436766182786329605095768734515521725542966671631647495507755627933744743401971167003975245044548816245406697185518430051386326319848108347268996023241466137041623550504889266411902587297953375989571100867055118159994499757325825107673460070403889394953049511696341404773113868871217551867620093847800377835689061067899118212756094816096185309825665914949993191966042038113839855271233724133018466241072543775550749791576026747857978353948371807006900706983443638559715829899173826471039218996450122381738484412491931275451660158904894466621511437013644371061509223840208830953054199148435195237858635105447508122027855516292191892127298040399471832080547668143799130975765819987852422092016771644658379831323087008332336168055158761434094155355548950395668180980847863333132669373163207366228551572867325296760947145711260800384548650710772559658762429877624664527581598809774261535056566711848238115288144975338724067282974827167630759925627984597331220384745860152140001443631366412804636203692083382221721654141471134739752717071536640942293519381879356881374382550731800457992012027932376690190140748007918996975809201928411741534313622438698342956551679143622663736216248524102127422129836126328147398410505286760442051813757779229211725806750087052317963257704780615507341507302303891153053790261534261526202487501289078669792436068579533981142002268032613372594069348402435790255134536443740729383061020689577044646554571065566702727830413853993425329158129591982085871437619109573095121659900349596265662353384526167302186224017357652633662449138614014020949849228922898804512636423196060015266646642581123018263338013312521373856779550144473314546460033778392163339059220289756199459296838357346927746763838265406660362693482867376624002952475242654139624168675787822427262871164692826074155521448471848304600008099925046273513467016093232856273956870254776352130098850711258024591411546166908242090829416658735935642577238163997601598671417761054621680394697858546855630835496295296901603027890672115293683534739179541521058122361414385555941510688403422099170221233783169089349124193376544666614005688428425009899770520591501150410182893111421243202943378124386961240584950931479612484162806266074519456055935347923829915873640872311269314706659824488793104601960468131692223568408298000846955690341074760896690454986951235090538654914421628712653923600992941515953999140567405196719891729002247103260929526893973252992992149047458596462762029568606309717201089904380902911826410087347823452833470573350334086510182349969178839166922761628741252482549432020254774052648557647293172918662319885196266267437738539205328560789611288669881402841093911823654573700162598759254578162749298700386095952846696478212349848674593500090578673527876123500275839168663216883500232)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [372366714822651027402136065,372367305118461386107787778,30506011840787714231125196656089614,5397335743342004957008384139956039195459459599,3080149569840360739476367481377,85080896313544063617944993504364599891,305895129976429694563031721,3464769506390290398902472146891758300946916658363438476513089057364677,34831632655246777522887,3050424501049698372594478258889,696981373615926283982748220930853237168843,111949290188,2416744296976998214634350713549,3733767407458171298338078071502,696981374102783355927101626065837685218000,189424401348636873194902144500269456086,84415795448678549124482310457865509592,3783299521305122770042350181083,361484464525216039005657822,70456386216624325530816945786311744223,9317956058027188911068416241286539404453251273538647956195,32470161148251430591205,99063208678,3179184780067605682467221543655,696973397761173752458366480077895551163112,2047375332365407684828060050179816663685868,84415795448678549124518348053125012205,454574999821002989960436463,379620269776376397172644592,36602447773617727249140,3783299521304906568672933288693,85080896283817780883480220993607146230,696971400267890731298734947268478200388344,116241963769,114096773890,696978714916565619247766071659951260048132,2436495720376259463439580764933,23909826915584906828551,302267467254038449236810505,37487134778853996600075,33649779844097590303501,36601258895891119217423,20284846164662158320711406885870354,23909718829193849740052,34684040540910610684694,33059484033738884520728,4540129834176256794,32321614270791040506652,3783299521305050712447506160413,37191554706249825000223,102822353697,37486702611429177891619,470287197922664710911761189,459410703171527897864084263,85080896402675740690495679971961871145,30506011840789780536690616122514218,33060384698677232180012,270826834600862953365216045,15603942083074121267657358353863061585866046163328791101367555441448684817569205361457,85080896402675740690495677771059338034,3464762923568592079968513691203547975624178281644643090383224070642483,422945697007586746081098858082298331333892356966817440801699568437,3464771153100419091149797223396729424109244743576263497127295649225526,3464771153100419079174982130629281002682085361829253736725776901774135,3464748115835626727114748905509311270470198253477169993255066228661048,422940876193427025596837218335272763794517612325629619238568106810,422942884865967385019773875598740844972379082504803522885664545595,422939670965385880436945085544836093807040937029569652624389479228,3464762924171316467169030448851351732937413985646362979722761941719869,422945697007586747543581777204592249219317052245406940588929882942,3464731657776627792386271647565714975917084673531188011225641865091903,3464762923568592079976186976229290319449729301937034917382077021068097,3763492480381408751883483224899,32173968282603196324676,33945143970446965807941,31583672463447323908934,308303831273912288226483017,360275538129065881879255882,360275537912893099765472075,340930363831959589640280908,442485446296811935570008909,336094069753274360757033806,336094070185619924984601423,336094070185633119124134736,355439244482743809409620818,423142632912737698656754515,423142632894712303955417940,28383337897848488301542588871806588262850370548646062994793047352318794583,406213243949297436000263000,324003336069786156507732825,454574999821002981101968218,297422908529495076428684123,1267801729533547841065361480540,3723878398533908715125376588637,696981374102595161235098419262847787506526,493256788495342665231178591,493257378863210619048631136,4278463442890525758129441545057,4090253029095270880087980481379,4090272371908672979719595072357,4209143638755366494641562393447,115168222056,4248740792394188442878695840618,4129915476241102157048018443116,113023032173,4169481191609535217681524431727,4169524721794883800937960512369,116242488178,475112864947218479671548788,475123491568991181428038518,106578025335,106578549624,484794307758040261008235386,489619974782594029768022908,109799250813,109798988670,109799709567,422941679662461129174889641403927777165678705376118458902979189633,422941679662461129174889641403927777165669033969561541869581540226,422941679662461129174889641403927777165652109008086937061135653763,422941679662461129174889641403927777235004556501919368926504852356,422941679662461129174889641403927777165627923407928727595823504261,422941679662461129174889641403927777165661780414643854094533303174,422941679662461129174889641403927777165664198266283083352882715527,422941679662461129174889641403928020673437401893379667289485253512,422941679662461129174889641403927777165627923407928727595823373193,422941679662461129174889641403927777165627925474180256428643490698,3464738239794881570200695942380980339198792873684375590150455633550219,3464738240598497753810674057375756081022052131408474979408674120702860,3464771151894847711125759863415878797288023753735394012716880783907725,3464738239794881570200696076201789071678724123892546008705916094815118,422941679662461129174889641403927777165627927982937450453142510479,3464761278867503783889506933600783453184993850066645293549925644016528,3464767860885733068713675553477513682587013785845811106327895737277329,422941679662461129174889641403928101803075816500061363078490397586,3464738239794881570200695942380976350541210243880219566206607885605779,30255578934535570725780,34682797512225863113621,4863988760683453336,4863953572553268123,4863988756925356958,51628377710591225501285828473597006636246464616860609497963425,454574852247070182097591203,423138205676125801732086692,19797969280834683930549271726267302,522736861222880464553241431856947595975592,3464721778320697911759122488183727180885478666275368538620504247802796,24795342688717003561905,422940876193427025596837218335272763903482932150774605271534574514,285340734711818994744171443,454588134028921648417872820,2476148492572930182314990345141,28383135668628398156565188145634922619610485016796190120872149058690390966,2416735833167861145145346497463,2525695107773648276458404780984,3464738239794538255279850867185770334629044099853867490791941609528249,26043881732822558899625518589287354,308312981777792936201657275,30831778316589461103425851427265470,2525699944067294602927847087039,25962752021863400147115333083208640,302267467019816075650636738,5709682305021128525822782831440113041165556678,35569592490168375712712,94230649801,32128386702617090455682827799567306,232514868320686801664279124362773460780835585125041878710209599692767574793164,2476164203885642158507327036365,422939670205163319306444303877571011892868264631226855115511995345,308312391481982578569747410,127827554252944273343716379314051950912784608837887166651193711456201510798721977433365460,2476167837747515523384649096149,2436525944407211570107343936470,264782796933714012697238488,1219719562930948037182160720064464384891867,411048357058066173695499229,2198811229143595156785464646623,270826835087190140470205409,696981374102783355927101626065837685742562,1399409259918295420372155219907279434947556,3763492480381300689674970962917,277154422952952319775224271699651992552,373576969906822835255122921,5709649634589860699391478786239914146945473521,3060342538067312729345789697010,696978715322273223973710376501422668946420,67797605706495996407872655087577996278,102285614071,277153449228916991009379161167478529017,31583672470044662275066,593522904539841064509327857251793105984508,460609592719251970575703037,4159633292952730481638818847742,2436545287220307378779707874303]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 279221969763523588886558381740846194338882742281668730462374556902237659010883516681202441240880026128632460297816825908409495940616232587516013468865034331482600203355046937115714064085076838632816533205209306818419036081510172782485682336752798790427002310495106660059182612111293865845527803112218417013078835056741229676416549396204437089009592003154968297934194276542186688993759739911091528056796393413562663561191446064185329075491352733749067552694980609638206053995446505382102898855691706990623633818105882718541975613317250941928295954458642187674157453641159749338140261876516618229757567250307138326166237103881230453023614189377809487571777042035883753826916339647689047036421855496880873755444947988410469026602979711971237205164893520817556815582967142860343517414459259381296920651432288752594188156300689715665317405025685629745848692639894276208642180926611916063188433131817183204935304654085044515449020241119974534900803727792156173366897969667955594226472268324917635197283301259013638932143696447385760505156371393395126593618272498684249991197693242806493186804428038606828255826493662065264144941736764239746551818088080057152489568557275303090872615109643852734575649824495690914315090583049620688775351519605780460929881621834003243490506099920869247266885259693519463721531543693449378168272482574001904077026216788911183853755558196098140818374377847430406803722149904467144299331937560518261318693096415915841798731137681769768338494804057381648891035853183620226793630479032266064345796282762091268497866046092425486720357451368244191219422578206713466463709478882900946996597468541326141326215241165659942809222207368976090408973035669903642060066392894104848732327285052137392756271321894534366574817871110836978513013628448110175153077034973018295528148794390244095430264767089652407981505946744826643485646739028977586457142263735617821490277968074107685201617710534279063762538574907243731560161996931403022219557169666204247973810256893164044615777801004956492423053714492507042388633473563007159200083367286175823436866829338508550055927631740302885099509522306563751988873640347414642420850425267818010297569813517849838705782646813455707593102548846872819348059535198370320101485270300455286379326770876400116358121276090649584327062440710747365564911911909447455668610974893201687868466355353417942766709808900677901492808335643200675150291541996658854914850222392109407272198769127381592160539048080480282216484181103631873154366375937066322245296872744274100134006549428751557951056113454153633836059667692781890497962261197572272814665947477609542982350376365242872969240667384669518160762339911985070019389490818645008509057673776912487811856632021717504227784357227926624822375413840704780506341929533514938362177881720417311614568193537613898615592609276150818289759622132994920776627197465498688299738504184906377393587839792688064049618911013090077505858301695604941778003122520694611673370373365959497011856279053148455791474365606684043165596661705089601296902837037270721440369637612536626752955308522483518252537503003805633267541966697895162783818423685889679942524441160235226638347511985832342506124240257377163664449330913342914440042286820679804724375333893484197613852131928750185190743957071708588965694584870311236356705423632056290784839230137635094409217366797918368308497278831579411659267813071560981411306219301962815525894467652539650875862107693695748031175992592160623788765691549488722139740941637682450772350124230422887263024100733859465164471984382336829909524505296351475419417053521311960671274994910124677884861203473644144186)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [279289906678997778231401472,422939670965394859903004846612365537246653145872442418673933523969,36601637270827585772547,37191933081186291555333,163513705180270131314024230653755333638,297423793973217209137470471,30992789678531565876379088396983304,32173968282603196488713,5174273840196140618334971227265175119138003979,3060299007143878265346250644493,61149356139072222536005628373580258318,277153449228916991009307096971806907410,275660472618516385813928982,3060328028448395935792596392984,3109858921414632362678089489433,26043881727984345999176293940337695,3050424501049698372588841573410,470287197976725500236962852,357857391305911442713320486,2832520458062155433599218326568,26043881727981984815934859117730862,4549874753373461475668332866597104210155805746,19148892559436573344743789872061491,4040787420632753455921579236406,1125473186273193690495435806302118689965776031868656698,9219876341950002712538610774481967670696676635023635520573,295010370147122172668812350,117291216067217618419757989511375169434893341105234,83086567542033778560863185592665513046,10304662541231287863867394925829210,304682955637978972663487579,28383378327897068621634269386441214108250419377759677403755503884692266077,287759176754980183470414943,2069121502376488532258625379062502541663330,422939670965385872398284650469766700974273741357220259488785669221,45677323562231731524274072920384882694458347560038,232516635208207957304938166665385675559828471570165366189636050442721516493927,32911838036754411625577,114321883712410851132480703173998287979,25475914766627096899847911732517996,2337507670653596706381431479406,1904769037846931837075074992589430127286801333618537214506095664248909832668486767,9219876341950136582348669597452271636202899130482205793393,1388516896887678726222996641882120607734901,631633201055779883844005971854961755233399,1350403942564537833399225782042702287707256,307094757591989314265685114,37487080986365644446844,28383000808003960835730605812021067723321174371577633714137782416915209345,20446570584895805610716864543857794,27452052210267646139524,232514205685637643504234121560348390433456864256297209763837054439261679295622,24096770406033785638477357816880267,232516414311868482750567509747721235425200884643665285067110586996676082179212,1904761801062291294081046012595628949768382944715256177485209763083928504267349134,422940876193385118498486962269892686165757107744470383040603790479,696978714185903634628921937929201616297104,27451889966313866501266,34831632655242214120596,275662537915365662125956245,25962752096817538851017280992877720,277154422952952319775224271699652517036,10304662541236600580203819610643630,46773628212527706754082531005969578700744889146544,914746799889189085788320324952080806714556,286547741313379242513243326,15603927253544184098773597550898612198721311715110464319846195434283725328335487540416,555397985947615214664174516283795818290369,85080409585228759254296400410623384774,295010370201167567220513991,696978714185953157066639443543868482526408,1372184672503469469728330842999769879420107,516713542176878468666013457419403722997683510306693115406431952088,696978715322273238481558189741706977778906,114321721037147482059984202967483030747,10225193418219527299371861103900852836386578946086748232944,28042438110221288938738,1361287663909043520254777381361671472127220,4120019202840044132796371836149,3060342529211758617482721500406,25962752021863400093072132722433271,28383176108548398882462019864208293264587904928211866774248329884545752313,1904774466815997451062368148718360766383619870747548430884694022479934404030274813,168822178809387606603971444087015480575,422939670965373899776871635713060776388128965270001696606092434688,1904761801062291294081046012658488500699264220017664018651548991698325589478776065,28383176116776926152543108098467735221026572401732311787441107275755724034,2416720116099134423836301368579,3060342538067312797528396537092,85080734113695610434880810926969330950,259947093583189105867267336,1904769037846931848594209838883470697684018119574352767030449680404200792548875529,2476177510334664067738701995274,2436561009897618968197820128523,30992789678531565876414268742540556,123626479682905264308842688850356739343,3050424501049752422387882269968,696981373615817302942164531988236096937234,291386101481408735602810132,34481304692310739782954165007097110,301058541308287839143501082,691536856231969060364920366684918390988061,207960034568794951560600862,31287101203049666485535,102820191520,4143813095423581473,461828407020607583086943522,696975390548056228293004827296912768933158,422939670965385879340818857546658905154277312492357387882440072487,4050661917871631396599383661865,3050424501049698372587767831850,388084079850297963568536879,24989077562165678022353925388410160,3423140386208718130,37193104124837518548276,304682366206947704148237622,304682365954746121257393464,3763488853161210035830299434298,295012731618629172311760187,3464762925778352591142636141280248759488314207956317572809374527561021,261155133526676654541413695,232514095190243565412147578174769055635239376327007179380877063752631297416513,3464771153100419091147603543644037708119883777433089860530243069975874,23204334450932379557535878146891076,493260478438632557954407750,3723877189608053051911195860296,2227012519653604516969650643044061765901641,224882634734066326877936970,36602447894566155885901,85080895838114635599865756829499792719,33059303711606328696145,24989127097901136677734560738090322,15603808674302179785763931399189653557198854613675573301068874414676495638582438829398,84415795567505076860223833260879027544,3773352469772257303688146197849,37634781048553328581978,3050435381382074904257051630939,696941492232277942986023552320022304398685,36749337333015270104414,696981374102783336583550101968689448754527,422945697007586746081098858082298331314084107412431741774138875232,2456268905473147156973986946401,3763492480381156539303864474978,2060145022143431281212756729187,44214974365898902536844484252674918008472383724901,2387032521352044518912463150438,2416735833167915194939288624487,17039446328262478808116511819330506884757200232,85075865751010491825319086883372408170,213350505431241029109996422274021989739,4120019202840080170391631830380,1904773562742534365252619182583841150112747628578487672025022120639216210313911661,1047160340257867416983986837446859718707552842404071313292556152439826731581373103378789211508,1904773562742386080608230929591159990071363668413310866965271412371116607004384630,1904773562742386080608230193924454512807377450589423745622042436501683263077522808,3050387024349290319090063023481,3050387024349290319090063154555,203121970107112593835695484,37635789863667294772608,262368634679266714182950273,43204940494870398008804077116720979331,2416724952687964710671736806788,2436492093451136568583164468613,256314705953921914972577158,28558890586300848794977315641630087,297423794045288006176939400,207960034568812545357258121,302264220284781517201022346,10225109599637741990550980380364518357369782053277582630297,127827432828709720470176400869855435602320677840139561651787918228575389573743212808281524,207960035433521264924695989,83770669273909663430756993022941996572589794909112113895251403,29856974723799453842295492119535054,9024423351093257324351696680136602493786331200223828909524,127827432828662669883983420428511371281563677201858889866437578489813908145469476328054257,207960034352611171644906994,238184952586128548187151859,84217731257951130104112217736665216157631919818442783208065402738050645405171405971704869623230799359]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 2937454518125279874656598440982036425205198315485707990387687227939592153613165643926329320460104138947245169950927607399639905619970466875363074107539001688106517661226654891038346348097821066476377638394013387138154560650120824748605942861954294259798601771594116174660668302952046097358849844884953299583095961468964995524461424193137496931957264023269564100425841470785646820054403270547636625909260978922078157539664135823296527811052470010380736167583831330944040847603306777117438911003150290212936516181514624235816301623000554677905288232549288259774467255851423833855185795902124165619601239681402369079034612701218135350064562917088712418951148726211993777394020388754476581223796665723197636192908891676456150158085675322119075416627589424322545434809543237493649607616041779215255386533284956678712864571131651701884205987209375976129023522281512020704488121362631320640212630859988590776260051183009571401466606104201896154434659750567726987999243604335265622635782567495315576658783932023505940856961919792828839489303605139397751370701578610615270710387923847344007135940929742271767868859806374857894723036979464120130166809534811198924073638748787062524339328079107254936936717372111302703679144879860459255793909851957886627755394037346647393182771205898980327049285878249943070668717095205756244925643894865230455048883472741567781149676462978428389804044066668190299355368005896452396413414143470591533385017676411407937235038844437883091105381782842857272169377323219007302107526089424371889771602847050834458567232488077071652525442731147722146900548481768302752676889714205050381275697207793013593206713584813554476841500549721386623610938158384292719795866234390951840388208702350322922744788726208598469927346732813485875537857728608122540469756736938650917421505053034556021297924152848117145420971461350152414362578202152026958858750333073766728335720312070131041806258862111767585548079613286732490916313971518397613825476323946582904590250811296301471172350652109654498068335998251585424807345461928299115777995488204165046450478895349449341709826232053769359806340350542473629490929205247702380327898660297541694750890321598339506444935086905815369734902595560258383656000207805427505411097341372605251405521423599731386920521935353310683145887034075629703260419319623411777268104632941670260737728968159352505698164684195544747456534224588230434867343963440493198805974251139971186546065134632392381197490925055002163156249226963432348168804156145776194344086065058329992169484579889642040977444730245695664231224984441187145648451796555684753627373754650335029369141006155251133688029121633649987927382575413416382607720529967194418769255057734044415311622758999745396227518261875382048197896410641699534463248236976897453906196497803937992319551513354414479539437008500367761863240969564219197588290683631327237664659539920043011118624535413756167252299919047055925885610178541937104045830632011649177079156359189788856443144047520878448976671090383927915284800808818547868356313201249152332038292253647143315808354243058824331489542102459553821264301655712392145125025976591501786282141634610358588564503006587277729384059815658273132343171982968714772731098553322192581008751178433852849534732443439891431880517602404809719375041330188415704773028278628797125736359958038914472367174603569141680117388847110705671386921306637492564115178990601260838910782352654309987326530915786019091617080589390521897194437562522950088976111710282375187966752324295003862533326647479971818521360)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [28383337868229004535261795660146297985344077238658213248661491456557358765,422945496753332415170630424358461145424547537725711981582796889778,388084079850313365321621172,31584627239762734587573,302266286590355729001455287,46773092951078822630537480711503114503351440514746,37487819466748268158652,31288416254140858670781,212694653870081251430629978591428779710,2466202654393805274084086128320,25680714304861597834946,20852822964247396924877779189243589,302267762492004611255803590,4413800345921789645,15603949481101195177890226254168208105393027740263032501246802129783012581402395713233,232516745568741410758714005330865997875210943715305259830383714947551021932248,295010370201167567222087385,383170293290662524400346080925110632539191517112377075,33797732162838648168185,67797524626382444011397843746247810811,28383405287843735772274064053456301127881093014906517795967214246651928317,459410703171492704633396991,25962128094038823589387852846210816,27585225986602111447124855753580290,3723878398533602450560311926534,33832128924828120125821589575048971,277153205839998114361271109541877128972,33060384707474399076113,30831481242412103922122629107851026,127827189972884205512127566975465098011163355084778543564940786642159549088638016502538006,13630789516704225927292148277976856,3644650234838800546445638770458,36601078573765005844254,3723878398533818590357076352800,3050424500459348492647939055396,2931567749578026543114636861225,20284826335851861729320266833141546,3882326258719940343936451813165,304682956430768640953065264,422942885233811207772622804270741762528188642417734778270014938929,33945143977044304174898,270824768637645866464059187,37488324131594596032313,3297028587833335610,4594082886394814267,51652612997558112591676,3464749760938204302039948295802996848143377056104240358407035455184701,35126834603619243171646,422945496459108248794452601090868397391139999669081703629049470783,3464721778320697911756929968086114690370678061470095857157818551279424,37634745028553745964865,308308554216915279507201858,302264220284781502705278787,459410703171527889005485894,308312390563164690628419399,264782796915679820830973768,454574999820965605759786825,2951402603913293970901254086474,4209143639198070324804252409675,4129922732009214690340228734797,4090276000014495575089557380942,2505894113692605527712733601620,232516303910895109898912665299817237530188337880561086704015538657228546285397,10304702129925102784113584255573846,10304553583165017636569135665094487,8600633083084024112648552952438616,1904766324853439134204654437428759879994835368061794773069644995032819982641569625,10385792185696870026159227760058202,33832327020622881016240913838645083,13955288212542417243650415401246556,10142403264408420234480365308223325,33832128924828120053757393903427422,20608176124192823071773857920720735,10385831800987052239343518724792160,15091123008167146522075523541245793,5274040587752291319977939710025570,10385792185695245956060604315508580,10385792185695836269885367168311142,19960169089388443691848181800869735,84415876746671973370733302711711670120,249923746626636680276808676727407648617,85080409535713576568276696927619391338,170826325554774173964777024070156427115,77103662238254380351997456043677523820,166172810535768285987940306368754327405,80427868191265308566993721445680717678,169496691514600756586147933799960256367,84416120006802767036113277992681086832,85080734083962073113039159651401113457,232516304045701425855496849844293763770431817698904265819903309390119527423858,61151628056164430698994070552520236917,696978714186309728532488657483610155032438,127827189972876968727473534138289344604901258917318966494767293044352762769426286109433719,14317775398827192630992840816747663542198673272,5575817938813371564616359048522071755047772025,128617809089700860333219428829049656055407378112382,1248192555934793988723529972610682611881254232887861119,1248182324174529051580930222212465619796093981994131328,60664682252001687756168255950697324383790985523155014730850186,63075309985768493241134599851028794506185162279564496993394571,305890702577699229794443148,305892915610443749014708109,37045548195469024042895,7552485264294540967122804483835803805975708950843969642389,696982703574217560389443564147258583031704,696981374102595161235098419262841076457374,696982703573979861394791368157268372234143,15603905024176706702282356094026371629054043839153591591275504065755233126961998897059,15603867963470372080310597427875978794279752297375061451333520732451760342873884499879,30992789678531565876407685096513448,2337478649939951478593531977641,305886274782577213576650667,85077488393296385530404268844738584493,1677068371670753600593998911891938563760052,2337514925536680037839022497719,1904778085208317735719602791048340522044843690480552354153108953713104787461808057,2783043960411833435905317674938,696978714916070380360382073191302124806076,305886274782577214113619901,2357267558304572857429726273470,2060180080992452322434877005760,1743228743095197694121862143938,37488323869906533654469,2080014525801965732132583763304575209906118,37488251812312495726536,461847149182795861154799562,696982698705854903083654755735878830333899,3070244840157428127491186433996,207960035433521264924696525,3109858921414632362679431143376,1143453312262792521811033493504168905630055892122345426,1236241128213656886281949036163660281981971737410805715,2505874764828293120124231491541,10385851542738602978499239236575216,305894244640800547561447410,25962752021863695295038106232692723,379621450422038109479051254,25680462072496139051000,35130401162714250326662263813971961,1851340786573205404646491160354512563904507,372367009952535204732903421,374785747035486605189783551]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 29017163165653157012534744230959728049412292711793595389037920602006476392279012244789361543453589267177748109609146626435413261033327101748858986575010733781686619360089312607578399460757777611759394040071186482615517279689178467858923031359977179929774921139167914875707115431744526039682993574689241807079384315156536415964830228388036990730644709979049183797598575489406837506674314455095933929306478041814267583866851956622949999452509459631919122678804938254632678644258252704162096577971458316204199690531158444890006885020106966976932617043626608957028333664579651540904551187748911876005057459710141145256800404158196557805329984594218400402441047931527617973516560857838222329548350605940854171635905654703509794683723792527918533217918365067906289597838013255031467878840926600499961300480593601397983677779392592922593923832179530278834346333134922012797678360874074471425832632171500117281246804154154821806061871432154015587376353215356237827845583428490739480268406615688810180978599955876940842989258424231245934342010608170039595809533023928868638139793533297391978231930151141774089813667859441001900922017073712254895231153271287469544216193700066381360144956486418376637323623266577434900248364158649030171387970033506214198958307970744386959529857727334447021814472815266458030338227582007253118294877933648032938233679707006339374264413373582537166809569001973071715762068786203999439496103872420300470033369426334329113257292853911985638030564713338887794335889199285986064307724017769632158351628130026141211069703076558799438682887680944679114365556714119985528368173081111449321227930584770208596939205264835027713945874071032151967667328339917718737896239035446320975479026709512330749453950280236488946953580189920582307060030224587855528423412194779331427937599707245459196910866384365078885881092785343832874247155838943156959607143000215064842977870819959635213420238914694012792481489922898293057585885399014525645733249483771469285288178300448395871517902154711596738279293415817564921820443955327019598941119635339613520874722429910126505960367154784366430321309290916310567890313356118563353375127286559103644261064280642634842575146168617133248503263101533638384424007190985033085660616167261757571650593478428049377727997259733702930197076445910667536643208206529585462384887883794328578885836408969145185277189598202334104612603160887385953562934369625651547333157911406210747514081615253562558025451989855875879407366784735107571896765184739315700549533415478528301335856331435254083727964566814884508380505239199709330382170892449701040886540569994269433270956959506052876305289790723247564271302937134542108929754762795895713686991169113186988523132306095880575137884821870539183973986080262240750746017878128136408562645352516313799482362397925898550795469049855005730671484412550205198246767823752296755466804972169859265077248812189297863885726098742169099479591126570035248455858255038157562830212348161631501679967803273395355746374905254725996943825418096520461924344928049615115336237280247290655955670339107773833748514789093350995997621148111273970273483956983840706444578941888610034137756903531052935475778018777024296117367839625945244517784940335381713653314840632196511082973541223184623987677762718236960112355710051418063597339357108524677061653185296476232781624605761196062399708000789768342404905066736940705468407195687122086100801177548588)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [461828554846755158048350209,1904769037846931838721182494956234444754203024230249598483541160820516194580602884,2525695107773648283055474548741,2831163636525122313425999403779822908119739007120039370463597732176200862928085000,3783299521305050719057461846026,960849276335010646989219394831348487276977704111644688,37340209683300512243730,85080896392779479686604555134277328917,3783298310312817347042902777879,1125512651768782366572054186870165770483756160930455577,1904778989392235739488553009542017590990359824927963595809922672445835342672470042,299849025319003227543576603,232515309897620347610398298827271724436409596741901948878128873874616946171934,30911541116865416832086569659441183,1047163323225803203953635353137248387628396633738092380785331749578645462904203688850540634146,64474454409112587928727811650118033444,696981374102545613409348063619647491842086,379621450331966117467988007,302263925118853128749948968,232516303910898401510629074309022900796789237209507028121572928485502556741673,85080409416844729344488270072202436652,631635859755516942799583328910709858902061,383169560621908991149091840032848311675872798493057071,37634727007558166061104,25962752096817538851017276697387057,2386996251363792715008245801010,3050424501787622185336264335412,3464769506992892156512454155433187536349436886411328369418900054384694,32322569069099636367415,299838396859524362634797112,36601366804141157556281,3179155757435102593695609921595,170825919985804215274309583064884650044,2258205755103839591112614518846,26043881718313825750756085666979905,3179184777706134175465432162370,307100808070002313457344580,307103760629918017554522182,37486918810581583503433,25680894418060366618699,275666375576688145007288397,275668146464145609403310159,23319422911065019686993,275666374730075200696229970,24502408684908899884795727566807123,33832128924828120053757395245604948,307100808394204299137097813,20203696714369596246749858442813528,308312981777786339131891801,308310915688318925056417883,5709682301697571530745411503067556399972753501,696982702843971547809843369277776825294944,3114369201039297802521342525196534609117524817302889111680,380172021611242407534343569970280103652041603674218625,37549733305516216919355087254947757763032488670834185838087652401700085902,18498547963760391418614599689314448,18498547963760834194522161316765841,3793203037191682791815397777554,3050356800613450073411470663828,3050424501049698372592063324310,25151445730569651220407800007073943,305885831898583260891947160,3464769509805131831643619580382435679259106129846692969387525984395418,10304662544861459577661835069661339,213351478877943934578174558548930470050,33057736388566185255079,85075865751010491087161078162454323372,232516966532480749770391530067274890711405103046521004119134776772419797295288,85080734143383198392956350007671038189,10385851600767780207778784365355250,279811905220486822755186775288039219451,2812672312627556874104831582600,10385237518433897963886807018217945,28383391801287781365902745429975552652051726240411694117603078633049924058,2476107384224474260752939000292,1904778990938456100462364888783854753909529116924635631339821634044031946472727013,422944692671216286530688298256145543263033542130056445755664998911]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 52103394264049596052668222087036965785977262354987946866258767350051097186663490343072217742309965826116997842837576896871354713667454210428641275806777933658463814531348144289545748742669556678459852885264921993290503922290164581098641236478630027805308385251486474818632450672937267121706588972442539654415730687329594904996093152128497608076484705177228773601869996747123541988738737328610166758822774882000405719652737666602895818606914160617940565214062387279873380959357017829552755569108676119932468255868450592822166049904304936727527619782133536893774865621728153170389017336213579198907303724767034285036935628087331519715070611919191930293932852720535201246947976220114156312649642109606971846993171526661607234253774782774326224836025815491954660644124218418682799787222080174251799592668051720444499978072160733824604650802768325509321528135918723891146723182211510387579479332875081668547355590622907609557457685105410506385005679068724357936731021947501221026606140758175421616418177567070346724586634862917757337301553831571244914658082581874550574405119636673041516021918137715219715118794434687742796411778423645899971758491648929221331168083417335749521469036969196342877489052376690195970440670617885009798373742465775362598086031284792202045650986646849003975458435258111855094175436919235537560768357199810528308496670012536129779974533086489613829888658860365985604069851123217252168503443258858421994936964367726599644956378394819518258153440641094149153771835382009752922896987818243931623285479324731517946689941662683117280743339433101358596955510139121581777017443822659208746818556976515710705293716508247278381143642223142247342570103249597100541369879650679960389077916247462392966062748511433194362747182849931046767084821265772470490201196111988273172350502319981253360542230984568284012929117426716821591881694416363055684831569158485987117489902405930988951938101767718327402494116896346897606496195628400218769919875154339379749091493378453480822277803337328216814555042910251904953939443924886098084146971410750698538634494353321541900069443706797339825941291683048497134918364533392497960422816492566892319960528586933898245195771896397760218834301284110263959876372077746211562638066938955412927952874499897503490841255807331089564822208743086800917864934474481913255738435561742272895680457989112417437642409496583373081360367296626906608323421565004018369874039173009962102436426836510129945723131456306384140170521674309109631865650818615142148534144074061295031805504795666720416363743458180267044209066696643392074767209997217473124039284277873569150413491167297600133779115565550166389690896998306128897413083912026962118664486844037865827308646406649524459061598998315134534931377333452027822685219130000348058717521737830513370614623291598506589093997410729312470617731349867994568594470414527630018549602853572318157832377272117304707081288999579710170065166815683122703620677600021603994547676560498957334152825040466685529531018151796720016996675065876006626753589707282211009237009905303530452241235218377397782302)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [94229996056,2525699947904559663630645043898,380830377106427428381631242,28383337874811424499057684576335060206096564549239787261944256608160621323,30830500685095895032000235791360780,10385851610444942238925406371914509,3723878398533368230394339828494,3763488853161210035821708485391,85080895838114635599865763428180501265,769322778442371271569328805615795951730599042503516948,24015492190628864643013307981308694,3464769509805033692061512325900782124304349009068055549695975163339544,2525699946428766116524559082266,3464743177313036972956789400384304526400194560115275238358293641339675,305885979634683029877072668,696978714186309728532488657483611497210654,127827554252940653515644078938502217370273844250203711522193043268840504861294878539031334,3367314186239072009213235208999,82577293218438441408398783088445323390632648976618819810804714216504507146317335059918108235521762092,20852783344124905237900351823291181,10304583293725960377582953639682866,302259202175839142352954163,3070244840157428127488770417460,1904777178815557791925013314246360871716786847340621614124241159340741417398870839,36601366995458328404796,3050406367162404153156858848061,110999949716184793549131951722867237694,27389445893480060909144339426238488235380178401903787493740263501106291525,224374230762842459901411676854159118607259936386372824576889598100350268547921,104453505264342919999652928331885537849408570198976185332632724450302492204103624918061565183321645915,1851340786573254927083765854024025227699036,301050571432061099081245533,24795018356958080574303,301049538324314381729178464,85080409377227021309897257387905950574,90624030099320344631605164236349448113864043307889,5709649634590590509568162839150330315360838516,127827554275181782231464084740426343515365763728112694608630374975874407211619966235091829,29856974723800339592247008747103095,696965421338087841423958048743962008527737,4561209626489949304987180383575250581177460996294908486530,187009140787678785109108533408582013316910578430679318195725638103570975470926781707592587,15603934670570496009572369614416982350466391453049910595523877926043581663696464552904,682516887622367035513571701285223902508010774352274383,3437801323762922980910928693978067664709500434269493247899649499603921,8511604209801407165173705176866345672890715408090980166423753516030703744953953926642656579855328,25713975966754985116269007298625875419518940809247566525047786,4715999878255221073162827849102830049550097590810878992651149244951970292409160958795415508232213820674581503]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 43528419670015790992117886431352451389826622204465474313274799503507917250113309864406050740036820523429243247909015520613165831790713223842468800433454336395169957127003019787346264970259366685382806992173487683709985909316421877777297494041267623314476490295216454486367904015436673652192361274237722402151630969289682521804207241622413510681558080712688873993783048950577073501144031987478109665729900591756485815416410033265137536870898070907715290412018858416682266698523309044193163474969379811640732376361100785315445260812529051802340292942952521949787505751102692098579026402507041407682473718775297725674289432910800093525858862136506783583508107780930173957892953255676659785946359590034950505515029662335725896798791100559340491914636182059018618943445362884284759661610018652518383676775481992583555987204285904758989335169634477845288976350649686788524482417885168336872525569651142532835576733845583093444608523708587636428823688942950636847855992175409684536888273327115093769058311750828512552278237993508815280132013405219102361498277754208303256077396872551310545041299757225660022724289542679092027739062205339415449671400003884823062781680096367669023815113608681295391212593035895083569040905632980517753119559766846153896601005338276608833171224577885637732352722759584598423781269504847947243656162041845945067037738528359432423489361023624935005737761700396863591971238447725346904595241776613906294299019393507034429738935874390832578682636596960264055735285729454244119042625304814273555385143425971895642168261225509841681461290875607100780053032438366637293161010909094350880113683405817756772689865302298201092991262648321719595413611078411654890835824833856151903483515738525999904350050917300266084059983173446551679269140139730650976858892345012562852428316394001003267254627570456572941859753706402320597998840230022027185527896123511257781036040623378090721913084782807448201631676726355120133128835348422732183264709218795748932428204555805085209110969247387131598852658818045040060730258482414023579899789585468476745003837934562648747866313498215698019325104512345343678876212973205574647354963568059972825573682676704536929394334467563778502261146029081599244495354618269750103752516516301468210389705767175284906647971781056746443368759448118364247383048368413280362874824418240864277702946769793338822139447883767869459975592962220582686820946151579857465423914138321100174992771613026484283441766421639871364774041799871161982191164834531134055653039411411664560923538540120826169801117216890522636131334890982459414458829134862296027462207140684219800996688702951429217196433417219709245931846938332507492321761945475403122022193281192413896892481044797302301695715490939205057007743301858269587664021000321401513810720515889771957319833154484216405927749516307069488888623329189185208045377817908309486501198741736506713350943059654650092639182818503751786476863464917494138630097490819140368986615045205227624874197266173619914730931145067203954)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [12549970983940459220141056732747681977960423569011990599086492546598367832903280953525811460318270,15603749381511398315957576404319615149642513341508849203887670905515389877998799955010,3050406367162458202950262367472,36601366804141157557500,28383391819389536994226308914980076861804975948052577911046534105438004506,658863766750985332600962139141530840900898,29856974723799454220641849069544740,127827554060219191236344989488106014454262748689762224166054954066298663597355070330414463,28396621405951763960486484759192960,1904777181466071061522685335311534905069045538494971931611998431013282744976188901,127825671862579506067446929871354900588317355653875642613081486755476941151582620364252647,28383000808003759968475073437968809115412472008185126039417892423282370029,232516856279793667213821047778389557742493536787010047946641466661423404721659,85080409446566170472139975737039693309,3723878398533872686337485448703]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 8510864373230165592417976916799982616995889230874873197839990677826999774116528384892136737726535473082318786956355439725114392611374575396875275957073690342310228287635127356741579302452743590143421478648016736420821842354296423367615881427362401440513501041569987134902375395088931314001179650631797006004073394655139311996264552867647376934500675410561465749709561827574527857924501382756336567412910624170838285120961435270103501384671496484899764172342594965131116279859281466625501985103825946346728248701513430122919538130296325678469976993594804693009203513545541510613903662714497092318462487690593808462352057250039465879608177769878291776099814112672329007990143021182268320616744122062396027631327964254658264805518024100930213852456491003768029079383480616209146236824238294261094612520501435964131060281664442060741446994917885054386575671210422961823860415244422011082550829111100362464189476657795799324446540390974976848179513039507283174341909425993289353059362242856075410415404402569619870013278316159743727234414303615806427164470583548779117201068744133972820033352893846986300447205555079075587378866023494274742855049940891937005531819974864613251508220667793943028135180880125742263609163751541057248280750698785210543904230358703496526835278629431726547563520252186250304838481663020419278419600750093859255434795512346899278894893997158615492275245771936217318523628311362310654478064733949385028835046545295547074916419670093741942021906561949778490028702984195341257662779997159172849257021711883683970421143451795179419178383512492138003216869165341024654367827724173802882698119747412981449267239761984332317073492344269441278140848830096478399376156116476677651524798290830998766304425719898048386287199840321735553525710421898341655901460960026188249573425515537896514767047490951353949696128025578342640282597626705175480792092016118244616307651496880559776897645107007269506265895971738312102144812485277870872826780715045775754624779096118281440262355120209303047003972875708338062156505164613035039436698330746032485628914533214041215732890316544005594584824950218074763686558824311359875648129107410044219443419238253119914775493613504280229621305720276597464518486345164623551107602154792779334243851451146755028377099271800603878293450545481540828797715991689195244002282761429600403844362158713638349250524114358264171217189837442674163608141392247338556354885026344089759238918039949779951687679593067553638566120818047046983833686758860662728185953639169681558945909762073281448121720436925896302984728073615816630437380146601858702055216224651080563915752482467169629321349922746043702046091654038422596703310449956536198224682926147489002800845033482291168713079078568299573453565596970570496192020593230507610476881940027793909845739254367859550807800645122787112)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [691528879971449522330355999681588249732727,1047147903898251313704525249506140550896615696118997869161722026413502310300320226245639087757,3644650234838854613822638237327,8631829093841191302476689260191927645102911893593710274225,136960947889554725993746797631514224330375608603438354023972651859299218212822347892782501800962246538938561452759826156984580680063685633728,232513542619161864545179796311170364447592597020037409896771382397848938227511,1904769038509566904334789626975862832626494001566853687629517274038612772034357057,134471443490243762224105332146567265596027457283907,3464769509202824340115516224945929330030926972565608060590971409049542,28383391806224696772299604437947703108029705481432014731667850258293893097,85080895838117053451504992681966086125,4659313303521505520550519718565833496407145732264487069690,221259843753730733472229371,3109815400085126236027799545852,3109815400085126236027799644157,82162260524810014311330989675249174431220644182627258814638079]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 12698940237935876939537216138132892171360382174699453397953982288283237247513794793648519429611266561084976378516762844903103794116758924564749595516445813831125295792261857878396787087547449671189311690130627546771753262091554357101951322605965506383284247189308633578146069643943799754258404804512450467024239674729180079913229901801529334434743016467015583544295145009944156799710900550669486752070195003011966206713990647029469543565036680457280890397232586374014513810642881586690457945609435727155068320103391146452272784452943444424278379826933202827776141374625368045020855288749830507726050894461380089593932035904880353724912649011052494310251545965223939328249287897570704230095287711156593965319313857228444667219905498448393240156199264659596407110436890245653102190951801508552173946800581647833732515221133131637411361564504780394237040722580455792371908229825822955698586710869249343258666743325592177937387344896201582759503417559165931044945592008340787534352083340530836453026653299280557669993204168303126698546533746160574858859063809458535454109478646335486416154252247974813064392648178079548607564578771565648805800143104215600678449546049160994041398031672582125999277582929407263320977815812931524765558713118512515722517161462659696434341077147208301018845669961164450056058705490510537768293837043409283250637754342480605961031341590059804683597206814129976617344503160232450458169250477785765659647573235969391348754961150776677205853820461933582553019103183696501100478965866678181522184053951601971613782795363317342463255131413873723620148098316564754490794952536949033058343667311160231050439296987350201920113155045208816692045498892729669441082428740080704033447127618517324900450903030896694669992209414834235993548527829940305723537116315893612611905729744771484090613553001938225545870791909627996273646800775178449989430389257419245049762349204204191647415637142146512829103802580795812911213869072483722037998182328202863787235071605024662666311885954631528029799018454744348250885703058415209925830916143851612833502774544407984667541713744631012043644942698664481772360628731598161381844412343917455168535562057743040106650889281394774096156224340842202485791261324591775539184691604920341675232225237448178299259190774775471281145280442167933841574992985254637747015126769514378459223630902178812082565691807208043168100905891631005650459436470458592332150099092905154523237311030551978457266452104078638625972468205229975497978277082294845266535968103429634293165234758898378871085141527445106000554648755848533575509196296645976723603510463485091189872896087321330704819386034162598908033955237978497181993389163425330483127813916899012266785210599833055398051871335856848572745236414736404972385677109793766949905625551499821006002446106971061014152255390)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [10972968550603923992478006673278454491239426104,1047147903898251313704525249506140550823008012729070531902528300046403841747795504045218080842,3464769507595788180212353878944363182493464895356126845799701505026324,15603719709787537361748892806537342618791400649775366373699293751391429400329359403295,5709557043887336460706744941948839520940173601,70272906270592817249218321153673464658922135471998126032020081535682867325236521099598812210075478311,139584558022762913957713793122883795127605969725738,2476165419748194142991620221253,310731276337042729928239430,77655979087678156912579589803603613437496211737838263222358464860735479647650666716374804512002451801,11463960660572204421821576761423483768721287515,1047160340136391319336925745191981940268220803336771657288658256734249533336195423931483466081,13918337678826078006918767829510474388391847895745375885180285583836594017503882569266208228714857,1047162329732908622000988884069646766876057268354347015952671271023257679721031601061211580799,1047162329732908622000988884069646766876057268354391617463671609612931649782984213421672540581,575683578888580865229524635397090789429495052112471182147463508916730178922155364518939941671971438111229,19959713518988996907161621033200127]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1066689330414047805910081701731277252758006809923598475876673955479206468392544486855502146810349715217200176616112778868399757965178200240238859632274428119784458012774092493324837631905945118297309473382432300599880474762384694684726366169238020662785181268827526090423289682869012744236494519067138331677078966866880171520201814276114428966102610405612690636155837334249218974903740999692242332431300944562616981241516850872712708676339571408431320370362968159632216286074300949269423576217507819397322019496966806282125054257712078469855639632066051673479349183786430748353270092098288436400138914663347742896924821501670145309516494857818174792300940007794242190769281719499293254047514990068720387277907238163579090364756382689846217719998052021725132927653916205147830080243746923383172295465141481290961503028921498225146555271583595868818338027846092796268167051752792566202306845428395007613974803193418498897950774978731739926370974322459350008913391916408672411662440807718695499490460134159493448894455460413170101803612948581552592849319791318352025971348471144333395395399353569615015392603485414281216041753791430913936104961861642308891227634023254650740083014586172010239917424830291633303853715517912031951602442109200871747191878478035627621032912394827416513221492959267889526390335623415445462634837588830409430584074607327868589051787466454408697011703140495220235351891275877808678835875573532584622013963483345749593407279196667419298611733687059784756495683778759154299413481296305450230741816257909635840750729754076806517480052959961984594866912921657360817347518342208368165204171891724245334995776109837306254249270460707495775826532647719051152621710321447225055189902421026849936901515792738065330148278743983241426317625540380425468212081401718765150597568973720907316270450072052341189728423086672864431088290786351806664182680440701629082894975138020282362628260778455532751027852776363050020287361033199310100167829487651821667501465326550592910704891800665815277727313934293477131768204800560699442460436590144522850396450236283870771749763346723811370202324936925878839274688986376270903389353950773380184054860795750348283592562166271841433082597913769094833382516625130516696078789761380020597465257524379889695053485091330997661731778184149442908958523875331985265148041714964950812556121395461503534722909804025119104556039883516984801673515028661969529906456717050562339056032537259774330890712888519557022314131132387608115865737312961109387831218270198864790628502913082700395374320040379547510693441450772611882281313923528161487638320479649640781421088370987767996228546589221123404982530603705775684739494581389591300397213901447481843042015248329647765956019733353741088597492033926551625912304177964388923476695393364636076383301768)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [232513542619161864545179796316651307972262103445099859760607503360936332438191,3464769507595788180212353878944363182493464895356126935891486335478596,70272906270592817249218321153673653390059904652634599683538324277288224658591639756723655556959775567,7009621682119155573772337597483913925585617463777547610327895334174818322886280314314274314810931329869491049,7552898376008953790556839704174964215010211838375639165868,256318102064608424292264877,7009756079109374819179892047246776632175141597547474919235687530888338584498987174555755069030842794284493750,2773169452988929417928004316090,20609196284721321515386389818977211,310731276337016341648780220,232516303910895109496932951955375773173671302789779849201138167696631113100222,3464769507595788180212353878944363182493464895360701854522555870653411,38633489337213949222225594818111316479979170105462246435872099012337589730594850851221285049364368243524895058943]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 971831219956941886349645301423765840736247587867888035416670319958466604869456426179650335634983596927383383269959379485626421198242971572271714050747253539304571351543966779285297756818361314285264111593720834413087652159902173639592368983059124592451743110248970523424746827063604994071278905451333004390896768325446308872959169064616206876041886021724421247499902186742715268475382410267666015022278080584068899566356481619842242436986089557010362367207554095742146322858882978855843550780178820041123388144109367841728584433313829146702637618683306586321854853735517142430438201136374719960016736891630954991821739992165838461647506473439610288810176428271950844926563709276333798036065240521899520499444559707163324769542521638210784947865494717845270557825655867226021767016395914158603520912267055790351701470699480663277408615550981230817933783174491024854986725698211060118450993191832148410592889921603108232647109648156257198940357693616149970061905699459602955844543165248873595097911028821543835761372079157165094007973097788384178536860589565706832514750961927130680588158825942935834762459366447692970750512247070285852540305159581401154245082115717236044403273858023084364768362865974403732445736676456090846566103902896152273290158100461454298787554757183073383943992611776070333179000219162626782990801444396991765863943872412288085823910015520474013871455464745309906007119678590837170139539398966756519954698192497573595692190732908210583140433772210010133819173692340851952192845759148056729591514239021141991028369351717666296055897259012557526938161890700682631185288435170587114293666883496932579677629280918566216552121147880970310127039161809960113347186904079488528720692892254185307929798732942538005013016743425686420443123295550982147118942081231087075714745898325087761279044173880081858315199481939429024614890585087270052195549963797036048201220173537144014201857713631745806943618009663350912701006790395394528579546113730959063090632026990907985401345731256743286899140388028685163972511124382164511910678140648363744822788191256157753139543537436109707617039496245514183686740402347865426225874618870847188097933173312264320013414690224963658609012691531402651120897270044620630581553164911508505007102483514651802928418768049497429345961050390276631847876262454630843319575174509630076723347486615208693610184520508307947692894649978512877204348060980753555103736911502028639926101095064727346106459102780338125354006753150331667896775395067588701266592553476409189604666642286778142689453559757807830393569752917119954006486632572794300365068317428972980184576600845550115130119931295570360820884924784991070379839695427478442679148469177143854823501683664946510406907124264012166390077436049236445266106029693617337377851614446882653327105284)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1307904922478602646890409578888692134099444653344068721613818056767615702434236314174840810795,3783299521305122741461758979373,3050356800613450073412544408878,15603942074026538891014986064268005556591359512416685128749871769747755682058191416623,295010370147117773816507699,37339579100177643253044,75109576449610175839352382375251356982,4169507788863406813614908386615,12549970983939244985384457048995624812636582151349769790015988278142744292197952113591148349631801,270822702007711306288639290,1904761800620498587155547876042922865903610786806110027638118758155345553842416958,10385851610444499426982449850395967,26043881727983903277318524911267138,84414172786542092575845192902076443971,25962128094038823589385652212346180,51629088920236003743927965668856248474242810266806786422910277,3723878398533530359980925168966,3109849250008075445639591144775,2080014525801965701904715870424972638727498,696978715322154330954464206320450073668940,1904750941136173994354112891381106164989808652451950572177310192773982093712698701,5298052459765305882971374730431906622218171470068685996126607929126222,5459812139768209721739376820954024406259994336603929431013229590621520,5500252059768935681431377343584553855597131699597919333325085063687505,5338492379766031842663375253062436071555308833062675898438463402192210,5513732033102511001328710851128063667607268625449010575975436811119955,5351972353099607162560708760605945883565445758913767141088815149624660,2379065194834043080646387495814801030780855819472733567982782721687209415960374613,85858169183361952506382579885210552430546374075080658012610116630200638848308549359470478931756461398,15603719709787537361748892806488317727260993845111633621902087787062263680967886712152,232513542619161864545179796315555315635842751073951044898649762778614411242841,5500252059768935681431377343584561831533202059388779889120483897945434,3031252380973716831505789364382859935770223261181774183298705128772856605973884251,1904750941136173994354112891381107626669851947601569752564260401045802762253774172,5513732033102511001328710851128063670528054461500430773727171201674589,175073382935954685576056300240487473048997333016800691067404411773490756554817899948354912,1904750941136173994354112891381107627205135173227948420184893585579184119668223329,127825671862579506067446929871355047731837809136420453358176870095793795961178389901159778,15603719709787537361748892806561889485842586655613417768955095217067279616823873711460,127825671862579506067446929871153837125455764195622540810552540523867686828699744882339173,1047147903898251313704525249506140550823019992293196159691732823347624760242072748765953076614,28558900526089675608294316799995272,25475914766626949163748141673917833,56377825827973983317386,24015492194255641885658020816924043,25962752060549764244564007510257037,233954512971087010327701327562836815246,26043881727983313431868128942271891,33102090922442304257551995165158804,493260330432360796088380821,308312980876996044913454493,631625222361400860412625312357990850506142,15603719709787537361748892806194021709077455891208382317604307776785466632909015362975,85080896392745624008163101531878469027,1904750941136173994354112891405055427659024570537419607063004922541435790079241636,25962752079892577376419072032877989,696978715322273227601225777172449145662886,25962752096824622490822376517250472,3169357424292756897252253380014,5513732033102511001328710851128063667607268633912967052810338089250225,32765309057824266595763,1154338820309295081976303237656927493959092,1904750941136173994354112891423014360179965564352342544704635034721713922530028982,1257883702847407272653900197303,696973396706349789276969820066295390449082,85080896283817785163665322033730825659,2466273990020326920764349263292,664292329748109851069134687919590429306301,643803781651498107510304058815,696941492232277949033013959748589122792896,117291216078104662915382775863175424173197870378434,31732093114755835899331,102809362300430294920269472145372158465118880983851327809104506713799263552809863790169901881995963844,1822468994720084232015351918023,232513542619161864545179796311170096838650214490260813304126697369361035963849,4040782583748739252703300103627,19489302076080480916655206365714829087684258070873404544078082294977942963528856186323,10385792160306032874743317551558101,144704362517361191149168922461801473905892040551895,213351479115639299944514897552012357085,653316937634229389961024018628655503364922577992403215465748573663,28383000808003157293112768105015372627310147145698693676900153406987873768,162184315222353895374032518914072784361,950852806093569372071737765356,7009756080750013111551768575846377835798311017071287798258084237256598273357232601449619686139219156417064445,513810151120622790387412478,37634672962157171420671]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 636916175169539131707687575678264993577458616279885527862479609857703780565301647298670026829835421374966046276092298515550327499189063409606839243323631511982813935105356133817407284885186767599537343502344412792647288495335836883395389819744973105307813058058846580890473117508290287054961196487987501964291967412735837742018062020529288795125490794820807257067693015680804465199735405578404358492580702280062226595093231607822382226071102843911346733795384332395573013906351384723294573501224215277471454194745709532145130930187004547306897243684799354257091270693177595005135320683312062794811776151616226208715036917541462090988854735632857813413025894495152311068189520970984821539633506915389767373640285613065330508767006741732038499932139015119297722994331783323489967550783560257308842950131745561934533216599651229590904184581737851854527694255595280967082966867367813928889054596393762548776115745367444409503637938635823102510617959309009338246735063811994940209792658174190940656736133879401618160057289449296660892019001205325559986134468769707476558666341924409587274759043352046473701394639767095142343294072946529193937139777725467708791847780637048202599848994630843398881479082953637515346291437939181804400128420870861703123770312287945370043411121997325355758287876543255896039009805800138320777333571487660864015591253887778221571523454423307565777980772440840578456507169507194652317298410786186212294180354793001362026864253434269979668106542017398191687856832123811591764089287104659664937509812161688585677425653322589354990242830188076298131253911200999358664293041667575605318545814639831664929563107257994311207970975748307697123728029571433947472706645774531151839583716612653242093823185654480367470406795910425322779338868160799317133484110137270890177495025334869363652199472816869451380856354732189836902696707368900789511527732974474127533328068234231594112618097427639400559628702662903697476275261305134582067413666754607116506116586771988831387659355066654855519482420246357308160624926074512188199127033293524161000801448947090030652712644718713304775246244297189335597393536842669471312447817325175486442387190111351972624070732235407928095121124430836595240382221240370348512558939679491356582874263536855978638363582946947777388773283125691657871369111931706346345438184217603899188690198338407487545434431824915141737279428968127446376460720477649592751859331993989775615394525992887860365132500132993361920585107584152006947170681482786442795349822622760448586036795315450451297588807766620957701463348239319992437219756186989624347086102103710118929290930978224331298529873189290699287325101067512276766340178111582668675823827952673917227442355986252474364348687040294546809275838898746454705152874147126446603065434942484700843961782632262474687000617572091095173410312022692728860093474503055381893226767699311397202386489627957235857189703189969444236344928321052614738175118931202995021502379957286920872377263657056894424370732399891237566306651738084475052720734337586160153033701352523791543442368252577247510472066350539611672983320958316691429022114591745296134525324103248)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [27156904261108635741696,1385312289579313118168610515048246093812328081527008467689550316063127445856042886737034423811,46407717481841114200939956253106887421053305564676,15603719709787537361748892806194021704692995553477499419946020367568797701064035020299,1904761800730926563261399759119803647256291864807734229183145446079886043414179342,37635321559668350365199,207399393302590817316156146370030852211377155156500554390855095655959929824176329862622757,25962752079892577376412467714371110,1904750941136173994354112891417030972566039287067522731518663081525121545962466865,10280484758273278022839746486190455943209337429475717722378184132049658469864402125263724666302002,1047163323590053593200575117499558816056573530205371240336467071280931652188338239587268603443,16772076944665936863558944037448405764874743352,127825672010801522253931762886145981876614288215171467482335316000888079435051431425683025,9024387426292149115675112204876121785485342576423749037651,28383000808003157293112768104926169633887303948450501649832833989724024410,275660767766421565703630429,85080734054256347578266549797810122339,5500252059768935681431377343584561832344538080585694410925125040778864,3179184781838457049551477845618,696959437215908855178366088571340316094068,85080733895756500629881883407323934332,615299647443525319996192575471843457674879,3763488853161210035821440052864,308312833789489389597863554,1904778990827893344370838976495425118610095162704018707758999856982509002075057795,37635645818847963885190,680645825918229661659851106907545137884809,46773628212513748399704158986458145880950144904846,2525695111019770718121760632463,20284291498607521620078488072302226,15603838323410177468393000947903625378352823720526038324004324132180429606826242125539,1904778990827947262618668205508367184705865519492652995644818862607274076147724041,20852842771290977060072776491052819,256317068218148217649934120,1904778989834041862199046516687972968410160460853767840862520991999848305136676696,1904778990827893344370838461549983892830687887374367310108249755583433133198847839,1904778991159338920462837667714214096057876910026293321401185868019658486059020273,304682365846727909316800499,2218584418816050208647251275765,957902894877551184045101609586953766518618566651981816,279557171622610878818266046575807562595979044342458591384352952874467780243455]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 2507633387393230469691990728339437622764579004459034739800211059488982021960584496316366000774135476176398298304548282481754446953558124929854012103383415900496922476598284601473701121093450755899557443924742214912115929259133979020885011918260231714442110230393453599414712250464320958064651017744229373489079982205451580784842267731066521994378028488242700555227875501369604583860458725904031097387662732830109876231315720605344772958378230177683709422066308947576006514299574451241067637191311219127995579215840936368411031709511079448706691973777368350483398957773040268889408226662758954599848800795423536863174579382242503193078739236509060897896744096705565480273086772666234752149723896802171010112107554539107205336982403086007177405116244911473218031170379650742574691747551566799075672028172355354704040821496578738456429163048488163625850152239650044823141007107450567402859549391416879412855608256151326647073735134651073778027580356222621452503414486869560568983644361089732604107783731478942199957316595536674156863961008545020578951293122181073815833438528519731332743962678534057048009220684294949221582909140603608141111749577472351084967736503281220110185316553820974930755513742602455176161820279709571821175117191781607620966468433872818723389143464876431873982021395135507002780392200291582215680949827072978533458894140161193208517272433205751774216699686625772186060289078685197134632238698493426089512998847945603687308092725989875692525735956411150675727808643773010134215820136335135680892321642779772698620426881225699173666447127000689011213085932007312909677093973645523059829991638815316822762467617900640531835782121793601268139058878150387916088920997281704924559617269604669755535280891124263109047964682888728307068803612037652678499483580637710393786731101599781778073765990723809175113061891135639214082754562450845410395029714060158267670888224779563095217156699575139505349996521976613013335731383717532370599846286205020263188968524314360421082583269215329156914836048031391326187738436245557125987293350110964432731325083508969313923514494356450757196315937141449138065085477745604070851281173806483657217245635657409616889454798081541651384604677026751137011811211201298296450841311923956748339071305142334495343699008954024147864271974547766019991998279563464190889481179696933968326678975648634399984815628573393043664554840939852988277930891767238172511024192695098574298053467345155479929484970047183734554063512912676759204381919836352928808477617655302710138109959536246112356167370623061239087296941585986514631009311388774418263901079981824005399828168569284289150084034395487160785558209184929002731325401042602004963590895562475623246210959528824547136318361732923915063937003501201281037262318169522983929931409363066056222916146870671699610272360409741340903968608580196478051164145287065190745817964623190316459449011109749709190093726816344768724154894759073462438652902043356659353013792314621745725460367140437866891422063510650072906784791004569562521373)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [15603719709787537361748892806488293780556309295547463438489724751015029885892089229491,24096770406034376672897843399372988,92082097029885387140854618016444214198266103771406,304674101705382885290848558,304685907117057158766309679,304671740017608549830668593,304674101200849984653275442,224884996043419553900441908,24795162366590892814645,1742361375101885261485782379924036588155191,28383418766168952731223321074845984776945236353903815235006455905078129027,422942885160251421811060139070870333141530554962674769871938433452,301058541092115064814186925,10385831793732464303987615941833134,75109576449610175839352366977792913839,10304702135968403554446448228348338,15603719709787537361748892806561895472153293162989776564676506987180061129637909180874,696981371100481597020858298937996871643595,1254941987093906008647429990990045891505046072934047573532493180181843074934493299263819362764,568763830996277529364077114080325347462156259703960013,127825671862579506067446929871355047707879777591228585830385008830527619929691684409127388,28558900523671824005078462306890205,92084594713347622570171094997176066742436989153759,165504058530152882499633200874245501408,24794856121816231621089,270826833519922070271472098,1663987280330503781038547448291,275662538653863638815912421,307094609675629017053278695,275659882034475649077096937,1257898209219372878658545168874,1742414545682505778018293150563763398390253,209388686248229963884777675362618135571780806636861854069481096352806558822987921178702330,15603719709787537361748892806390214064478721667249261375211544589729001008906710954491,291385805829104797376524797,28383405276322592572141868070373987776051496448696717658401901806363783679]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1242305487230569946114291733824706917047088182428481320436784441342876533468111489574069695800717766419950189386399808740011870351285524005104628539296355590334473472627086105125064575622570147240050992099691013394726853910240573525010891203757697684649308640558807404339285302406377665994893481382729991482310064160038654194331401316170241175047829113162309177594023092670408203956636542921094784407478227586066953066431575437808440685368844094354085785555067891324420042895729935569175848006743441773162239328065515723496608871773496264962905815606831068064851203815101300146137020988797860523756201006607453789710881615211592994809026559598613561061387803796272363562453656966161749493370614264697053872084401550338933062201376095138390566694391748549699020263943975104364876632326193772797351072037628037776911590358319174999211810022081211515274858638609143174329770935793005543641545827833732141393630021060340771742372362985698985996556359465973763511639320665329149276330946882748920700437451527561525867364794471026105281278107953689912339068205271249552751014721211959666183688064131540703393878491382592774172732578413247514720910238251793036321282361284592863826264885445046198501161421331554435857693460074176801489090857964083243183801679095477322751886244797843833153199211046727200286072753585107897756553556935127626210861258947807167555784222839346609777504357718209464251216074119521269235888113425717270861207225616360099040153719279274787383331253816665838118036222427703610871470073800491110674048785439303495204803665795337934578825059389833155352633318278509226222916964224312817062626674089259800531099984196758567859128403332508767158901872173444142600268869564818230746061297866779970409510516530450112558583052440312644753205396711854879334293751886250135234273051343535714002749564383717407031797576998131689648668178033031888097500464873149254964654047869385613160528403587704719818841604388673826910800547844142744215714199344188814192484269208038075846504015729370220429059083438864758780150975264801978745825601870372505241363430520588527243117365441328434479970384191643151372018680388891107860598291174520642579041531124434947576691496291065952889866520685837321858061835770073033273009578869671668106964931181340099371142843220975690813046181691298160719266602427139862378824745788579987590877276396237879771027005346447531826504467159389220087484997782287029604403766745460143613629387463654236670202347863774368602461514604056716345589810732358371231746849548446925847489298831252243910708326750399503432708640796132995338019150158707579614310893432395672896925341315798315389141382113834817252026051613179815253030459642291163163375831193155030448900436966863039560920233929820550116873727628241095478079548721063196492855328692661593340734299247507658125184280543236441189559341649483595017283098535584431296296179346485465527486443986314366488991773288872913776281260082159145217029811185042437213429)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [232516856117994485458613546587732449755106350803416359528509439348264617816583,25070325999303021796384427176112648,162183666145628870042725544627421131274,51628672045519331568585823077478331497797176206533426120929816,459410260377588336681726489,2198811229143595145788197155354,51629088884311197372106373762221022522452036431399222567154203,51629088935201780510196411551261981161257548388083535662985756,51629088899283916271152141433488222712422176897019337486807581,51629088917242848390674276492375101936839862642551436574896670,422939670867228333916806120955939214987638477393060217287275885088,37340155633507915412001,372358007833314454061363746,1257880076069948437562737537571,232515751690299296718894347528837212494409548856231639228007232224031314719269,28383418766171966524705996591869955442477578184147327989695054441570284070,3169280050826692272139925959207,3169263123504034425896656482856,3179184781248035068031240811049,10304672454427731124352693495116330,8438482729259723576646547417543211,9817855003816565987181850761933356,10304702149267915897954249730961965,10385792165142178875053005404942894,10385792168770284481455795869626927,10385851542738455350496855082742320,10304464451482189035130752357806641,26043881727983312981501561618969138,10142165521884764038231549381882419,85080895838114635157125884663571362356,71786750255154611560057517348058444341,28383000808003157293112768105059974117707776299442203256004403578179629622,253908023169185266345754480522927452727,85078786784434550955072997396774302264,3464721778320697911756929700319259353919695696496274885922200325370425,658865096222756314784053004264524372423228,2047372673341429404631597492482462769263165,1904750941136173994354112891426011900127268878859059776342253737060833507936514622,14168810935221840753216,28383391779893007459911035490600116539548203055293249502576958122859868738,1257893375286981864413713478211,1257893372925798622978890543685,9168609895973645505203130618917447,1339473700024883159549133969806997539009096,1904750941136173994354112891426012631235090034252709935502350555864041142020682314,232513542619161864545179796314093680106928371040218550016541712583030697308750,8475241526905857464135842235075168843751797328,1556478519206388592714859967408858803650861519710631191770834046302850098370397164992752464466,2545513032424336043826134102614,1677063049809188957342965222160492345078361,3783299521305032704646066975324,37192960029470453772894,15603719709787537361748892806194033682064779571299521687509452737438977117455992959583,204721720537240104313964916775036039777,204721720537240104314054990967412011619,20852783340498275064686309718930021,3179155757435102593695609008742,175073382935977302212377397166213856648002372861549054611829045042808524475846367731987049,29856974733472189105285962174608021,15603905025986841493187864172558328077007586703914439961477834537096498175322323071689,29856974723800044444341829394281199,1904778990827798976328976311430004730595545029762431523322061537895692109404353269,270824177747237209496007417,422939670205163319306488905365974230937477058984242066415206445883,422945697007493946937975032065410259245824656634259130498346300315,3464772795389947734521933617649023401092300569883716484685306897806335]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 366509253973710192652633230717091921131813846590471141990514779231087524959455203309984363332988729131278810425292996911388562355494140388687598041109037509959985576808286960228984641601506582024392516201135103503666331137766182721152276265856173970926885602621016523335181327560530119831102353345702378825531185290989756297112750333796040254879033729547932479137789487073621714680052155281904762917044420394672678046213632951371092791317855010472275928125724488149928754169689492506695487475692860434542088187532980301800532892801878715101088592432444699744282069353042252155892138512417428639102479109231767257087709564086877340757908161839361471525603792268827347296695563911323638119405091048459357119997822102035787870945376291551888073988969338648088887866349051665771759670154809992322629378154633176199083621667006989150560135002376272963343005975808421622486798231457102065483509209155224924944156478197539855105460819854372403258074123162653784657453322518342754545612904715497209510759077033735213261246155770779420818766318945956880886646659017326473664646695556249428121016197365246976822059202132170356702235610422754460588184494213350182145499538471922583671977290241137254238267661688445528003354117533576197495984770536918405745726096858896755232331672421941093544683965458400062878679212092766084047380314833049233226074969262145944363881785584752446160990792981910889573225010872726253818373422099268746293105848432746506169303128257849312060504675552091872751858466539999649778909744789957994203850947439147824651325339578373455503269247617722264226695140745253912058564303260486934938770744422330990861661382490427023827731281786499888539316571460721384359923684490603671775613861097220630191080494927915399778093275825680233940203259048819395630894004758277169022950736145665568349639416415444153200346108310594733513374685894140802603462602800787371293649404485171490352041721522820982331828805016564164210212202372607903791432752129608471734371899289372941720637443709382077220258547231691158835563877918247332224117149379169040332594556638952587866303348062356303704280156586381814297589192280164358937146581435847760208600011972117795685458927565751163590148420156403945535604087321491606979825533104563232624068573156774732124014258130335180351189686142095609412502429722603770310103031547251607673740704905498491409786035367094656456826407009400747844698054846200717498108435367669805375789480612684500025193981030853602258167136541937785965950278914698878218137907197675551435190316391806706518328915987367239377594916396059059886849219171487269036432838787317410899428218945381220648731638465724511538953020444611480425601783414559657851643719472104625813367654072703489696039837433962899063286969997844692699025728738939890968640479194608429462436091161896115668278619544607008500079912545637641959563182682162195112597588268685601215839248039606754921695682416388836314025070583542439126408060892338831523933055877487264694034276247672601055733691118172316434065877267171330147358918664692454959712560670326521235536502908569687236438113785175410988948226042446333268604137129780529300679948288529836507912110280)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [51628377710591225501280383955807401237484992551774165067019271,85080734004733911041550745019358295050,1904750941136173994354112891381107627205173287512148643494805209129295681322955787,3109852884902137712962876290187,28383378321313443454305186227545795415928676195226211738227401638462534823,8194737283656926349393194939888998,307091951777225333433185657,10304583298561663710102259663943036,696982702600533162113296851814684260578686,83313890119839401773350310790973702985539719804290,422939670205172299868987132093031415105915119671622077355838584233,696978714510857997583872163037142301586862,28383378299914451188812756180731517224754823271068601509684995362600695251,1383072381936917362669642854726074405008858,8578333430335950649180317785993155812879957160411863653438365137768751888253064012578063299556859,127827493566755375049854709329301717451541662123243435975463168092757915012093503068878335]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1003770791363643353306793949050024863103491382390172955544038581443570878013031030755195633010146238320296442434582989676090848182604049680393582708474676824832742297230629306493849827632810588342714887388169012039549848680220583539858119073927294041995613685264000273285932789447260598800761663482803581173031350807196658507103128031030625340247622049242295197129153207768970625154711275747467298055809863385003436601151822014976645878076583426736630575702286508295815756800071826420998612608558905449680930965573900416987552690514130396536857103617258629814393408792342864893611795721560023716387036001343987749003693935549623493321200440814736795454647253052687336833974918119144470487686617282174987773225093438787473777221895406552147268439691995265245066525366709365590454640164254004753593975507157562227453044157797095531499711635379312516412331415406866937258995619598875865792602369034506850101898603379081436473508819562703946678885306420298951659060338704796963427338029919905056957800024702264899052866890938977039110064987446156600633299622884423437001290328982558663589251747694584857747378282944410652527728740011069601284081668423222262672583975456670956973999400493489294602850655207825623497637831965449226623283671749970307639567472395914624963065875858604202506151052586415022301069115734029377443159480184403389812524817772805355828847503602340277885971108716262865565451087125958006458460929166929158168838750482753091153995872137157267981997895494637913564397660406605317216920704827366819600431070519257028260006746778434616783425685365692588852805329546769495392838707495550849134929508372683600450098166421501738751917492175176591111703981124389832588926454136274973068562630955433750709156570881785571711505295793955232180556022862227180486088402351627577089220492672121097224658327676266147248148315692877649480832589334079701553293968855600933119497621279840997801556681816109976123509725363010496970089608307844744335874010806960998364168043103650471220512001557180886712356612770260173331081659614006748066514521109786493678919955759196431193868764063700539843745779290335368142068456609261672556850174195224429024549484647635957622140539726003810830193338292255806234637145773071717324922149136050750777823861904968782363063429441319324831441659622288665539921499424811486700607879041837360753440231895872015930724374748497694443045920751249547000474886835751041297909355664743460875790632319538322102797210788427379586313057853050622286749869030606542780803662707244320642519119129449829381208365767878895787181791023237197354535436954272453182877146243068121182912008663626466717941292831299664530704285202909738068610421248657188364204208270389780120943135591603835301693640866361562012907388065737170134165252409003005470941582456113788222562606730308854154321887055980545370420978328885024015170874130404339142253)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [28383000808003157293112768105015372606041038820222618610896194172531684997,85080409486188720408187519901994628803,80427868191265308566957683848541910761,85080896313489654871773947971519690478,6302292200999905456699265619605395657100927606259977205520,3723878398533872721526152509202,207960034568812545357264659,252573441568004149662038090118461306647,299841053190673176907659033,210378477620868030871779098,275659881097753320232761115,12282972604449131225085079335724430799516374044497692750004856608930837378974799815120980709422879,3783299521305122776650426038049,6302292200999905456695941819419425084121746431363595024162,4558181610442864421,15603719709787537361748892806194021703596512480886379087276525099204623474266803943206,301058836564314606005335847,23041778053987071111786897221498665,3723878398533872699523302995754,232514868253286933991771981129068898521411462426261600569750948564959870498604,167502525319324692124102191981284439855,297423793991242609478186800,270826835195344703128057650,379619974628471217819825971,28383418756295926024862122134788844920317026426876743999089846033956386612,696967412583883564673603673563081403021109,2047347418577496177410013833326671870900023,24096701071720770134685415650768696,232513542619161864545277911959361832263826914700461763545071865448313164871481,1904773562742332152480945304800988515503523045944319632435896290866022331519514430,256315592190391944733570879,31140950614475461441344,20690147664607154918396022307567426,28383418785915008179273405716381935766782071532086244582635094074075297606,3179143669062061910571241387848,252571494337839955330280902384207968073,19797890041791246993900453969016650,4030934966409225812622025021341983980557225682209279089514738247415627,23204007592447390921342438517290830,25962752021863252519130538968069967,1904750941136173994354112891426011900127268878858816357712820868253943385276233552,51628377710591225501313053722217969654003163194266240645248850,631607277945756658586032111525663819478868,26043881735236867899202532417648478,169496854308734179446474776504597821279,422944692671216287261617539221391482177749589123656259394201368416,232516635369951174829297528452492976629741936466331821735148453798608041326528,1904778086644083175452043639605346154020806545940874471779382325642626058299553770,1254941988854872150623181490984654347676250603548832501529052581524110071656409690964176582642,8578235628734474761867470843954303392342081676199160541164644705185880797219712039012686121613311]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 200067440091536333232874415464227048282424569768723118935745479556221069931565614449428080914564616054329385550391527354154039099675532660070932385387996379356480020629298287234824383883705367987464524304398177533445240847159729560054452503700873203281404826204502791200730338864925264417109164550121191778746009250950941344101563962459385569762448176741991143692241108840629201757601925903948445678806945644074405893955765489281804051433830209357870333586009523233563930380146877902794952263745979170121290030180718224734480449899404073395655539275304604411497575583377087788797593655881019487983648050275643018020455308153503763665072747931416226056619889899481765771119584550629308470422818499933189063771520081438262975552464144922568631699808239877159918396108208623717685277659149423740162787362550504848226551796672425239941295711290228878426428920936514335855749400372197395972881852122386618531438973897958414876361625561266853353201198681330209140068586829260364896884974435127836273074428188137606931839682761710107025098557297086379885240682822438794898428638742702326434051092496395064308864996480518543541178833714272525803435806876412982438800284178269549235981399344092043174600874562789750771816209579991931998607384443722543861352494812169424411862046187061644337256662841925440556576770234381991564927150142740562025661353101729429162179510186468820505940422683433298910098363888158041329600826904307460707052802282687239735627639320264520463581000669776033376795932936082981741641866141019795801194276623124894041326666779410675702898298407725482152307726696796595679221948334499983367332782902678545950098646331725281376391489571548280678768407294496904534613240521496629606764573391974839956051022536932288109850614459192475808506997073807061174045441227056826995570768321825234566977527358470324709765898266014062509840687117851948400650071069233567865339844411378882603378709392714775337530087941759711847694045854847152113949680416270130791995032991434382030573690984496632158239548758422919595723976955143340362748623959113516628932142298691200253038788044045618975483310697160091504250493558649156497891615677670095306972750265296253284031905035950677037599308046500921328648196774280632263158337180529685107896909115092358564728870122313265207606044695219586272881067419235076623204532024669063060075343526379627719884392359451253331444170323680876056102630397474827999979322353164150036368588435458106077482500160323028658806085428228885572175146231399348207931643926485435262322607025994493219770059363546396089619384015471482987934425198556459955425005170988823392412611165200650911594554787440487148380582045282392874565375537210421397906233837215873373341518613873112054269197697617113281337194848321781111293365151530819034164901753358822284675516426742911220530907036059899313711050193325415466137720842969990437529532490029284824097164449926659928559819285970376080241648789982354057970386576169284378433979746072259989498399690480)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [10304702164988673973479291074099235,3023906820312724585358606580021371297151064699408345505507580717097786676280735781,1548275167686072005070086170120998757397784008599019229847169190892138294679316683585568782377,33832327020622881016240913838127146,232513542619161864545179796315555181744259273958451949037716173314129882462450,769322778442371271569653443063689043863234525170415956,15603719709787537361748892806463797798606961184736574905544683717952971523837130848604,11240904191311523003599777081082356993914419586,310731128600960571384052099,1137503542844043086448464904137471580765091573717514636,318456628403427540572113336512159326674458277584303691686805247407184027761045,4327494379747882850363362187299205238773875834706945744367048840886766,35450833958894656310176663038355089316035915673407370457567744406292707832,1499433551965117714179152082977772747911724987540527102801080470035603508947721184488132098559]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 253966087857587569769786803666263702070349846962689649435621191161503337734594641440173886702496760714376547821759634632308445830609329508581292609514221323841680502703534621664064170077899344885958793825994158987742729396121929230398679404219701194652994273627209682357782564445026118678456077742067927331241239192035547686679585178513115973462068873742091103442061678228202256637715648831241079629223346742478302724281636165935760450044191625642091132987127841437601191306224881291279993639217253946936675268747277634256064796301705340564637029025285461193707854870264970283943481637595742262332686745720660248047290111469445986723346181106544836779579566655771290900693706431703997102843940831761056658997993814423539036432590087776208148124158497789181882138317148373281374693221116859441338929953865343613787916260522470629763732429553897546523110677066965647680489351060540334133390191432993127042893725464859781577513415097015420976735223001701364724557709028343362335594349590144186835363066863972561194759057100775898263176804235201857222998357882849153650799320057096453890968222764840262497700452193745818642953890824329622079358026241354983086708909666365438305753159955669379902985651203248099778410906650298321250414709023706137260718929982417543443934683449864058557306130523186613533128193958910296494527665234989114997212488458095208165212989292748177174914355857896691659042538079086415509402566185015313491832547364248329435457869115506454295069454078932428662488141018237806960311205870380515382892964670307685126382286156882139569516752381677341474004093333438590969134326097446694288189150496129039446271575049247060234008375935258807245951287136125386789041725284134713556317817258757455009728191804441869798310893887974202848093892462620250631680159021063950401076834015964779153580434253583037163750354493757233146427952909220941595455047435809903523960827109463786668856390032252689143677832256664698511919132037206730468347587940539319542171840681747642978770395149515352207311769678541206739585633444116133538965515629921785374697492563570996162827339834532769122326158283989401665391247295291046769286367496439992509843465254814476290878462586306950484761522772815174924817160840357732698236326907099158316516440699081352545305395567507464763905293928610897791223027525503147561244915774441295452934415767313257998848471147180648537942657383034728840989343651331807886840309074354254180887413575990625989066216896820181236622915134799425230346923441230682963735327949974202942648835083413119651153828625503869377560762532437296872805970273855874440499932107609370903853110058678571351104708137925881290534034561580800185835028850931702448484412479442853257136818403097991628783159181198974977978708828437839668560408313433772492353957226042283052820214011387927169624393785032)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [14318407026049481629844376046253218470037207562,28558900489821458081802900183366155,310731128745075759459646072,1388518230497209830032462206716756895021767,6302292200999905456695941575683886629301848910220353256175,232516966532456060774181446245138307292735376130050463145756935966030555953912,379621450331966111025314556,34156647478486546852604745595632381,6302379016025868685443376639780573196547177500328133049097,37634745028553745447706,308312390509119293929667364,769322778442371271569328835378347788589071576412896058,10385831774383895787981550281210768,769322778442371271569328805615795951730599042503392149,3486193911581033170746695662487,6302379018583496550772456746637021653800672784726014999448,6302379014197564342084386379861537553694958954585195985817,391731310291848526783262535030191025876109540609606247067845780872729356844023,422939670205178286179693612240816572397030564457089162467993369592,3464772795389947749488806822383128810994947227874296533727179199921150,37190059333033592273919]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 67126750226227654360179808539967702593436378370848957517433845877665843743347698542628044792408024164594587615841998448095179331485422451008000924482585315922305141803185910258897857070445102747290834432354256109369718466858896461265423745811614803759215817102496207499167417782348776878899876313392862374300018805214512523792571815267486822798707481792796871875862568879288904571213861845892306315682838494490408329586968113476385005265023138425722413515942988011593365990606094626407019481212415554151023950149180231663393238408411086982155358790642732157675894190078775260247997235996897860468044705119835714721510972851026859811401721334589519186415331306354401203129002195972002350352960726090351506393912666760220810523985328258694837899907091138853313266159470285294447002356741581046169517958098218418671335218470891338798346820707244441275303791660999556487562955218362586567550446846229175734203785859072286668953772583669101415042199219454793417555600602179486987306898560226426033709150786825592995947184343876920515999031779810347091464178502283520712975868995867270856489999809738858192948972757283494924780636751820740078940536469779217644258799476601622080660042227121204566928882919868453733203282947324716135580113631001665555715575952373864150425568574675218631738702710209173665579385108875462114785869996699398713093414830383508104913372558135031406603768592840227631231192049335752085344023329134707614674101149519196284502591560904045193043354036690521433834873822215694907230285550950478233264475945165620427098407262846284788766109897441915708818073070064924300774424233361882208850993409059431442253884236197118013826556666620221183432080401785402475328760611890164365541342185743567480609392880784351140812418175736753260511038409273475047578308024667780863668494894879158280874884799191132801715335043959845346970468711733501546711876698160885546760891766000367264852788575137893144025923454292928921836538084027050459492068731469541926692873804700160780182429021807544540140200821522879363447286591844150461463741725536471301094697132663369528488624169893286270793779484565536359652507643289130178315607990777033939516497123755505482403263321232366275610878411601091096699750745757727906108443021449410382176455040453293576107293024379987033624576649334661443866693265298589016168948572571953257273488625926606737858547403571757153789609167747379892515921629593534418908995475680281095508774825131393360420051926373279866197698396201028215742221410035795747592533465952386486026010889168296688845280487481518788603060667779332475117186250910815428546433549715488325787862628850738909627463725253894757318849507040298260113441532541681820112462655107199799924056416745026734524327503547135210112816905422381629258507295328260420316656121177483849542197290877932518503579322588822469650901488168225663852938872417502497787824362269810089806767079796)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [422945897874749481138948786360235251887695516416875928941860142105,51628647525590677892786389138324550565514430224842958838873115,6302379014198144210462203828346588798357463088020990114844,51629088884306447358002357202445962905469110978151918372568093,51628377710593417887578969108963246294673454620267310096497694,51628377710593417887578965121035751164304357173032934303513631,51628377710592687136760302328276148667341223574950421849881632,51628377710592687136760299669576718664664086307037938308791329,6302379018218121141439731017086100445621602029812031863842,673062992322083862466883648819343709424715408380006173825126513700,653316937634229389961024018628655503364922577992403215464943205413,3464743177313036972956789534205113923494123651999413919090379160730663,51628500406018754589033688271839326062165740943727598609808426,3464769504380833113064494854432062415729656628258899716197186234399787,3464721778320697911756929700324703871790500036553003327148975046179884,51629088884306447268777596342592888408217739148493303736876077,79750602738553392329226564774005798750600900633838283137924145,28383000808003157293112768104390891864743470857910134375585079918153841858,651671433076908183918869049446098153266028909990625089054948900035,28383000808003157293112768104926213213295329914503138236745376509734075590,28383000808003157293112768104390913645473734308095286204094352827900640456,28383000808003157293112768104747763688251742281561565442539594412993461450,28383000808003157293112768104390913653450238305744321961485130537997614283,28383000808003157293112768105060039462554426463434916866347898058472078541,422939670205163319306265832558503339101509636654998618507339283662,232513542619161864545179796314093680150489830918052091561036854065773936786640,28383000808003157293112768104390913653450806252839396051750889456640376019,28383000808003157293112768105060039462554426433720728703155905029892652245,369129250526455637861158029787765050921760827564495300963362297784046992669910,2416734624242149630103517412572,85080409486188720408277585294250654954,1257883702847407281449993223439,51628377770457621078880744833031468391134497683159523047423274,1257898209957242648199701642547,245252951054120384636087392799660195125,301057655846588688633412919,232515751609412875100874040719368682456696659984833669396712473971374410349880,422945697007493946937975004834842860001043243221017622967971921210,422944893538471818904472741002736313904143773278478610648362040635,33059411797997385596220,422940876193427025596837218335272763794533328361284609417839295805,422940876193427025596837218335272763794516403399810004609393409342,422940876193427025596837218335272763863868850893642436474762607935,3464731657776554193689290626423367202142380423549541378061243557788993,37634672962161467309385,276876482852898336198147402,301058836402119036642311499,3644641772358171363414600105292,28383418766168952731223321074845984776945236324188418588878870790800325965,9817855003816565987177447614856526,77100497796108037216498384104569224527,22342597011537020489568166041361890440747724886425986595062096904453565145669939674448,2816296123794149034565791535207605474173270290994634964535743922887562772999191889,6302379021871875234766988312595312527412309578951863221586,25962752021863399948954746429095251,301058836456188620181388628,28383149140367780506457210378311856614955247936817875386837659702151527775,28383000844208676928085063203070680320643921651021885075643964270809365857,28383000852438007519990884777905510940784557983863401882179869229492125027,369129250526455637861158029787765050921760828051302867399387448992591271345510,1663987280330503781038547451239,28383418739839072008781238419273114487274013459166454844842014227074825599,3464762922362603807285680464793806970292324931489894140333343982403054,25962603507745050016952017342152175,4314014406414307530466028679788385794829018339938132958872841917218293,3464721778320697911756929968086114689640303260806627058113504869268983,2379065197926456817965378394754811964706854709949281823821023868941471889230839290,104451702841931710252130045624637644992734606667961437324059463845535200654150816287787055533737000447]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 363958825934532294818591508354836299155613158695166751179397747289171759356802264821420440245577021278351865296623096465289636018923947316487968529683286295287972654585448183905946309921252818537173062202709875192319164883690432112204350521867237270525088944046087176826455530612221286421227325769617021046991020093118368645685640407413236830063375621520762895106498662046383983019274892887599866945304726446040570229645365603499078272244188823647892064238297296000242598851282316033541805455698754475277579979432383516752565429955483617522108855580018643013582717765804593459403712004572256051923765349405863667409004817386797754626275898822627668910829096299023413850843074095257554358227912705568019131835806316424377839327982748311548982408226210766848291119491140680484707989107411626018581672743099865965556419238535611076908552543598627192614768748205731935833432495531114348621435279250420550421777143095134553742347425733883267415783174144761820278248052985492032684968441606228994820015082627925528717946254734230294012588572689606965101104739177972914475562991320034247184715409065262518526567174753867916227347199097754815508969533163934190219528665558213050138655745045808594551663462267283798403726345495760128603222230125949685684670153439882346048593169723969895527863928604352582954619744829419294161835360174424485279151081385567574022206987227250391575702084054629925934896620533827155700258592897252875520876830343095838603446159954621895795491696843229106793009713307354213786577514597281660348302926748063099751753212301431084343094619636614731381395856937487281613000692655125459587168193055524573334529276146215025765190940809069228650544745229637302257600710885406445024137720101680299014968780386860287930504542865459166372185604792520289083357353812533986987818325236830340323633224548647029084710690705712131494035001867476466329888424326330126210108686141496111198438128302352350947314969088291665813282678061599507237654363292557403993149209664363457180427649927178254642919836188250693344011608239534086485043415542535851346032993993539032359002048567024108575309411128522603467066642182041519991886777814898186148465687732464906151012483903046135414530052503900542886701812775142882666378407548533516735765071788927790290818862712349400541489835413487661148700694933516127075019636102654468655645133397431534391668807199538367271280816687298919739276450618593019254397552904616973106148840415773089087006234179318220744014826346870239717309745936179899385244030177558248885274990579688901768932231640793314717252213123714435905915116294693881699204473717599265501996024184019856836313242729471103385292790469677433495763826150724878021809141815890879539381086618353436711167248520615238028193013236669746962357150711582394822142578535391330642114730639203703899526090035344908332673914895866837368128903466887998140285129684916748916321713087149703645274049651189633147421726673472716819021570651130693822703574335812803186574717262435410121311471576596084652520019758478266673404931844517024524044114348041142031823588328456471889747465221991226131370899419828803303468595897256072487073156091422840074772758121269026788194321325429663548522582617231593813088229540153325502848143367400638580)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [51628377710591225501253157378526250863675821733551488046644804,19489302076080480916655206365714850044156771047373784141162273237580003430903466344137,696981371100481597020858298937996603211485,51628377710592321761350964949031123119071475139451477908438835,3783299521305122719464814526262,16771870052986848982499217930693102550410673976,51628524925955447460551418253817476049132350805621557024440123,301056327482821820817915710,6302379014198724029837365624548268727032551945420145606493,70272906270592817249218321153673653404879088424839442457539807470243602961317000631966444420911251299,3109815400085126236027799715684,422944692818431650387718136746739540948453280827942985785886556028,1548300533174743349637339942672449429779756406620831308937978713566989122167952736324468785022,51628377710591225501253153390517566668927444861992729574129552,6302292200999905456695941575990895759044497097810533695377,28383000808003157293112768105060039462554426433720728703227989012209647509,422944692892006404683719537213299772087086665069804321520833445783,32174923050122514120604,51628377803389272498878402666690836541560787897819726470889373,297423793991242603572084638,31437053287174132055967,3050424504739119251528302051233,696981371668389068341547059902327607148454,20690216989249354899680421005213623,696981371668339543485387276937086462902201,169497016033159251158911077429206138811,3090491791108113785328807627708179536631346617887717805592161075912638195229966277,232513542619161864545179796315555627846294140587101455275379571424030097555399,212697087977147413617145313459472187336,1904750941136173994354112891423014359956985328309195096327563943934684056648826825,51628377710591225501253153390517527054846187729823932802154442,275659882142562040134189004,232515751609406291876999837045693139137862593821171895744449161045043214991310,264782796915679820830588880,377257298719252171060645462366721134842699661765228972744079215560911328559059,25561328105135856203069499519274628795050617933280197485460942464182402566741323333601,232516303830015269494941525295493806924964054177031278375036548666365026680803,1328608593064991703390007661594432487735268,20284826335856732030056890752548837,51628377710591225501253154720070051296940801643456348564668390,310731423892980938812473319,310731423965038532850401256,422942684243974002754101303392203866409901690422200290929237999593,310731128745075759459647466,51628745605305293131251022948907718155884631266541824197443563,28383000827751019859862743110073800689022357060934237798447690317738983404,310731128745075759459647469,3464772795389947749490268502480874457207442509249599126750236377006062,1742361375101885261485782379882252998787056,305894244352561382026788849,165508683236476939823357141791163629556,310726995665383608748130294,102809362300430294920269472145372158471701903696575295791571418748745653360928214744152883854706655231]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 2885740095451040783361635107154121901018920448880196285524748164030298390893939657596095979720620831286427493900218938534800130041751184047436711756004108052347597169377649385253846940287572536303184284490680341322782157350817515917019562867642735941808375393137639327532445243801001985724165682964817828462942741407759454510375199847694516511950711625684079903417362208635443377215923583657953524234053882480705665799551666294827255418467604941125892621754935852261377684873521824435283708703811239809834109192722657922758819075667767738908731282004577778227129580823739885345617632283502152290533504658479767808308901308475139338549756758446613434624037334276805098572125472361580588918742226864734366643243091961708723606985273942993647296805402859272182945784994095543449840263077340942192632035506806793016972934091694581521755087345636620425589668259994182920414712858233458296547715368441240190638411950632904676330047037816573641237720922446931462188869123575452491890046084912455211476639420672979440636242513079012568945081660332739608432742092273598637952787368470299924778136803193112395538298738854091279240608004920866968497729368791124716083674816197322691284168415106322709907614648801888591897198405162636371143597118575810644257877836911014708402369635754719554462547984283278264345605906384450689921634416419588171252389379352821888221466479514463749169525496296084673911233316003342263334619441313249473947901187132347519251489998765025940473501743492483557885174165934933679556562074617862964585494896971154464359461644900700048406079939425597732568842364342700593138998444148813223339822336119664545392952429952078673831931835804357584442601142547770773226604100731062871180007609191426309843206656151301142550264800112165150331224913614194143944324788488678525627857136607230534885846979907857694331253255178425818232139480684152766547041809584731880261436291143776811284116438059466874985490636411533684351178507687573217943835406366621257749278504548416912689353372682255043735151339514116047953034498667516661301660986444697150010647989333465473986536460862222761879513095410633931447291921052661832715345154738623471231739175027041999389312105937711164208795131279878350285116480438025943588026212490137381286056032174477541264688833427054942148194258539370464127022683855340421033695549827058801881938116569482555259454223227801838895799035941709115614543748864098428483761470018951321122819242160979229330952772786831820691949445786894226832986366232191230791571381251101247366140111331467866050439053171621430739826067622418830566303871161536378906815116474437028359936092191687608221579019884181310867982957359799030633509424230192587712969349844785709764570652152764499987821200314122599377748270235793935348920025563229832216026328175272497858724422300065197499012794640953050497621100249881098123061954853471139455302762356089259219485902032513295770225150565646346692421053838263451288899898666708203958778624150748197699766956910028212162868661518444128281664433422071997263523435176521024171149)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [6302292201000039277508662713504775771370939597118742904903,232516635032899184138754098630725176671841797862678474832334460362541224607835,51628377710591225501253153388326917820899025479418690860400735,36750094003724708790368,51629064364377793236133559490435966367960596668800630730440801,232516966667292004450972255510785421988522580662813548640044775858639828074594,2079954714274128687559286910703878406127717,2379065194834043080646387495814801030602466214701213366327021158798446241791262823,6302382007352917595773562861008090673268534010473020833928,422945898487843479918110085088124377640700916904630768666370031887,422945898487858457387112481413281165816213059054481751446742024603,3464772800412561002850456282356554158655608076071069324537750516318670,1742361375101885261485782379910840301109713,38633507698644900612664144589084241080355297083841609873738723883000731723432102992323715931928613065066126688759,316485695103997243419561369261198058902584303632740232978460531069999338136744275253118832008229084495838671994274303]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 654812581595863329619872829324447163917020967277968150649339610388420297123490982231847579915222763383443769454473048403294267858985947427906626409671752912948256516250358009330554093480011846078069340016638842221689575616230053103900925036050253557466036192468648550429426168223467866113808232376958064047519689039531686471579378775743909619595783911689590547264635648704570719645531021266934511722198788210084179143305330814205244971746903595304189794263320991220107674877658387765872953431537148637268462963208951977310439791455923863295950272177168817056264437862619729435960639156041326573832283637668099792559392974663489099620921946881142257711588576814743359256483982703888913321994703524725803360015615201030958792409048696312246699754345041063399229961411965495264629782680405905262161769668091737576233804988154728048631338606578224527814356989971790220185709796596143720444996085299024555523676779477461232403186860742841496664106987672112506347456430065143968764053974578314915486390085126624074641751714412118328138464152325627654429287440470282519582043625684721129747075629926308085851775389788003730153645911689889333062573551211506910309226450767256402028948937968951285783097864595968842908724489339696170883325205532201648644311127970707802667016809845251306536767963616703917060310694004409542586787695618395154676270682724379960223973519500812806624123837792547803928363615289863504584740132180918853154683486658956755085911365445177098758038202827928564362755217671891255496112289736963820683629507940355427232523199454150703342590529087243604888794347398041774100919801743160114344179433111158836994013570414000566377351335894255316876257318033933108899595833281073107747175089093219217571003916239296842216667926827113876249484937141337008477894657007953854314102811329433190605097508885607214331584913694123579385195524835601637126247668191075522691423656452677758921685213178142918341826787266303357849659599169378407111839070237465320793674508634165533885503591871500248687183402515826500921425972642455629588755014992422886974381128898567846446719844805572685399352688936079833170371412083567379672835723565149985877685264669689779005250954740783151988034632212866717686864285064524872882543585464891261336231345070897385166088482958862472025258163745704614968170800708567299265559211545284820507655458756409191327073902043584157737928702367621848514799532854048073756686429070907906671899495815748149022932372439407205102123740795079665428099329189051759972713840600050457255694375672995405802873190516968446928421245175139192734915678470262087410903737497511578073697813774585954259923098998790288293115729708510335963018357328882840564194237417214889089938788198595738816017620534468397333408987182983073166158462989858296887094558002288179159106167144395331447163220984300230395555588719720878998267448270178316121401)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [51629137999004331044691172496108863478312717284234990944436800,6302385000508270871242805640762906598507654146780073738944,6302292200999905456695941575604600438052969044662805250758,5709682301696273456530777796160423772669625036,769331548879491952348450192154400699763594674232542029,51628377710591225501253153388245788224797707873887473216963407,13918846973631380999981606012121827105888820540540001434493874252787177274955261208851294410687325,769322778442371271569328805630310145331891474418025348,6302292200999905456695941575604600437019951387533676299165,422939670205163319306265832555844882793023527631952952356049437693,279811661831567946107078723662437827582,2831117514529795127996297561426639551057457139356792577542792800223578260599915519]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 20367695027445422467061745124152096583534156463969540765004660631960801102393529623607765022843300847588928532011615998551613826982981047888032754283819878425138866280342367185571133419919793677924936398252074299604907667958874687587673418409034151216222503853349222208826403018322253574528128220061661297884809951056418053282126013347011552884905815676306784985639859686669440269151399471380950516093862910341006490144545767549790217416942114292722045925345138169629000796956596088634014763245568974549471594185554437176683713482638034130166712197267177428922777789745634889438973904477725723039708530776161517599753623698881101240577338207587764946032699321799898246252388066739748677314693294151885424276806731323138668009921476580293025752539197664088438108550672817159727203173615736535311076351321280778140137182484777612118433755703559065880083409788144097938135677871948531885077552316924039098977554234701365917653384145592246025739713919468853484335529839971209099426498586818547411942965252977138686882430255745298289619902332923298181534638105382518252927633299459092209236220623605423329190377179725420201944492554350416503051238679243372626014946278216699455462721898225643541203073724318479159043679142865605778886636221384920527396421286555668194344247333372590025249940096366358693790297179226322247627237659436245472014589887867579503123886877909302960011871088832906147396267735503981756068599392147865925796146404610891962444032725833119622109957905731182634493958194417225805657277939785102070446414988179068859848391244627859691885611070799903219257802217299680684537503356990470174381570918033422115604872203547585630008449006918318635340269673597926809978271300653592513989291879830589333091137677624828337177612618543399308974943336799426758749036486212703455562576683089383563050052642580402393490862638986011159502939134392254842384598439951468074695305366541637742078603678590286796330634210219737635723513588623293076776070160172804445548796399250770402016565641974542060083237395446118747945874285446694626990221899149778671423110979671016093521187633484537317327954081819636781501653535509802793703720422136009593228754987829393207496625464472868510450708793642777503319042368632928399519930155424262060019694574449319052720356775047488224650607168399527311434397602648921972746647459068336797896795464703329278589603666353993460626317477789716228040834600207098757436579782418339127530097832602213798554874807054054975104943968081457320984889722864616060773218818868043832641514096409107809357296369456135726861882706085272780700265450456322047194590323109134851865993666633139501987166483278546172687981520704880335003546078060495271961023393726157705585371314891324930628247519185547893955822872727487014306977410809177771438526323023061218282832659961936437152906929484578602802090050122346092333120269417895357155133073)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [93911471977828524361490332716771966763989140948146]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 179 s26 17408 (Replay.Compact.unpack 179 17408 7563026790526973187082117849414903638119311423305448892260453089235084160483669415657249546435133641890072335665315468667675511460544986668737595258330830976458396370889070997046697568227000936384683950659625279905656495021672572098278777637309754002705402193297981561150477968056877509462091851991952677712207543506488116693277648379962655199312047931447672915070247679987636413125534458479906227073425432251929320560505405436288687126487573005508032934493396696301059399921041399951928779337262537132431461679384279439377808528708404445682797864792142382578900092430702306351081242871723165141077826005781217360207812877989210340618587324428371045840413520682258434202516620198190136227040953836310166788236039500593264615452642245967602648085118229301261940723135516524703155497597195681564637238145368690486601074494119306498933704706892786374828160952303587312888549852740186366723294242203668306971485929595324027684721679483182062508351757616500)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337520583504381533067566164953428495056247316044888072838447104 := by
  have h := step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))) 17586
  rw [show get s27 17586 = 231584178501592337520583504381533067566164953428495056247316044888072838447104 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have bit11 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (231584178501592337520583504381533067566164953428495056247316044888072838447104 : Nat).testBit i → i=29 ∨ i=44 ∨ i=53 ∨ i=65 ∨ i=113 ∨ i=156 ∨ i=168 ∨ i=180 ∨ i=183 ∨ i=192 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337520583504381533067566164953428495056247316044888072838447104 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337520583504381533067566164953428495056247316044888072838447104 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337520583504381533067566164953428495056247316044888072838447104 : Nat).testBit i.val → i.val=29 ∨ i.val=44 ∨ i.val=53 ∨ i.val=65 ∨ i.val=113 ∨ i.val=156 ∨ i.val=168 ∨ i.val=180 ∨ i.val=183 ∨ i.val=192 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
