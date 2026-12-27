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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275109379))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 10939949187) (leaf 58638879653990817760051331)))))) (.fork (.fork (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341837570051) (leaf 37934023614467))) (.fork (.fork (leaf 37935634227203) (leaf 81922811273347)) (.fork (leaf 90718904295555) (.fork (leaf 81923079708803) (leaf 90719172731011))))) (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (leaf 1105927))) (.fork (.fork (leaf 39033266823171) (leaf 39033669476355)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 109410601984131)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 1122313))) (.fork (.fork (leaf 13745036271621) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 22541666230281) (leaf 40134926082057))))) (.fork (.fork (.fork (leaf 110510650499205) (leaf 7379454317793297612932)) (.fork (leaf 1138699) (leaf 41232558546947))) (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 41234571812867) (.fork (leaf 111609893707907) (leaf 111610027925635)))))) (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (leaf 81000834017446539126980612))) (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 7526974222789667537028) (.fork (leaf 25840603766799) (leaf 81605370651179753903570950))))) (.fork (.fork (.fork (leaf 96217938927759) (leaf 7600842271574514024582)) (.fork (leaf 44532435656713) (leaf 82209907429036952849072136))) (.fork (.fork (leaf 82209907429036952849055752) (leaf 97317584773263)) (.fork (leaf 6493974569610265067656) (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (leaf 1204243))) (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 98416291111043) (leaf 116008477155459)))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 116008611373187)) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 15944596496403) (.fork (leaf 46731190509587) (leaf 15944596496389)))))) (.fork (.fork (.fork (.fork (leaf 46731190542357) (leaf 46731190509573)) (.fork (leaf 99516071190675) (leaf 117108257235091))) (.fork (.fork (leaf 117110136283283) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136283269))))) (.fork (.fork (.fork (leaf 7822122132367603810436) (leaf 1237015)) (.fork (leaf 17044108140563) (leaf 47830836387863))) (.fork (.fork (leaf 84023517438318590189256710) (leaf 100615582834835)) (.fork (leaf 100615985504407) (.fork (leaf 118209782161559) (leaf 100615985488019)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 118209782145171) (leaf 118209782210711)) (.fork (leaf 7895918115861830975622) (leaf 1253401))) (.fork (.fork (leaf 31338296188951) (leaf 48932092846103)) (.fork (leaf 48929945329673) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772))))) (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 88520954929301) (leaf 84122774184073))) (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (.fork (leaf 7969822190145161560200) (leaf 1269787)))))) (.fork (.fork (.fork (.fork (leaf 32437673631771) (leaf 50029859676187)) (.fork (leaf 32437539397651) (leaf 50031738724379))) (.fork (.fork (leaf 32437673615379) (leaf 85232590957989897410068490)) (.fork (leaf 102815008776339) (.fork (leaf 120407194820755) (leaf 120409073901723))))) (.fork (.fork (.fork (leaf 120409073868947) (leaf 6862900449933387776138)) (.fork (leaf 8043492070650799079562) (leaf 8043618172539944263818))) (.fork (.fork (leaf 8043618171440365453450) (leaf 8043618172539877081226)) (.fork (leaf 51129237069845) (.fork (leaf 51131384569883) (leaf 51129237020685)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 51131384569877) (leaf 85835946946058649289785356)) (.fork (leaf 85837127537679366701088780) (leaf 85837127663781805736280084))) (.fork (.fork (leaf 85837127663781805736280076) (leaf 85837127663781805736230924)) (.fork (leaf 1302559) (leaf 17044242358287)))) (.fork (.fork (.fork (leaf 52228882915351) (leaf 52231030431767)) (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358))) (.fork (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)) (.fork (leaf 88521357615247) (.fork (leaf 105014166282395) (leaf 122606352326811)))))) (.fork (.fork (.fork (.fork (leaf 122606218076311) (leaf 122606218076303)) (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054))) (.fork (.fork (leaf 8191210140627843104918) (leaf 8191210140627843072142)) (.fork (leaf 8191210140077751713934) (.fork (leaf 1318945) (leaf 18144022470681))))) (.fork (.fork (.fork (leaf 35736342749213) (leaf 53328528793629)) (.fork (leaf 35736342749209) (leaf 53328528793625))) (.fork (.fork (leaf 53330676293663) (leaf 18143888220177)) (.fork (leaf 35736342732825) (.fork (leaf 53328528777241) (leaf 53330676293661)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 35736342700049) (leaf 53328528744465)) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (.fork (leaf 88521357598865) (leaf 8265006124671624773784)) (.fork (leaf 8265006124671624773776) (.fork (leaf 8265006124671490523280) (leaf 1335331))))) (.fork (.fork (.fork (leaf 23641983311875) (leaf 23642117529603)) (.fork (leaf 91820295217283) (leaf 94019318472835))) (.fork (.fork (leaf 124805644050563) (leaf 94019452690563)) (.fork (leaf 98417499201667) (.fork (leaf 98417767637123) (leaf 124806046703747)))))) (.fork (.fork (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 55528088969251) (leaf 55528088969221))) (.fork (.fork (leaf 88253503491431971867082756) (leaf 88255274414894044026257412)) (.fork (leaf 99517413499043) (.fork (leaf 125905692565667) (leaf 125906229436579))))) (.fork (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 125905692565637) (leaf 125906229436549))) (.fork (.fork (leaf 8412490009117514285188) (leaf 1368103)) (.fork (leaf 25841275035683) (.fork (leaf 30239321546787) (leaf 56628003282983)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 56628540153895) (leaf 88858040197222780681601030)) (.fork (leaf 88859811084653856798556166) (leaf 88859811120685952352403462))) (.fork (.fork (leaf 100617059360931) (leaf 127005875298467)) (.fork (leaf 127005875364007) (.fork (leaf 8486285992611741450374) (leaf 89462576903014139050622984))))) (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347826474012186542088)) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (.fork (leaf 1400875) (leaf 32438747488291)) (.fork (leaf 58827831894059) (.fork (leaf 90068884478223274941366282) (leaf 96218878664867)))))) (.fork (.fork (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 102815948431523) (leaf 129204227498147))) (.fork (.fork (leaf 129205167038635) (leaf 102816082649251)) (.fork (leaf 129205167055019) (.fork (leaf 8633859947400709554314) (leaf 8633913991695816810634))))) (.fork (.fork (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042)) (.fork (leaf 97318390292645) (leaf 103915728511147))) (.fork (.fork (leaf 130304007577771) (leaf 103915460059301)) (.fork (leaf 95119232770189) (.fork (leaf 130303739125925) (leaf 130304812884139)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130303739125901) (leaf 103915728511141)) (.fork (leaf 97318390243469) (leaf 130304007577765))) (.fork (.fork (leaf 130304812916909) (leaf 130304007577741)) (.fork (leaf 103915460010125) (.fork (leaf 130304812884133) (leaf 130304812884109))))) (.fork (.fork (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)) (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540))) (.fork (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)) (.fork (leaf 1433647) (.fork (leaf 26941189349415) (leaf 61026184060971)))))) (.fork (.fork (.fork (.fork (leaf 61026184060967) (leaf 25841409253391)) (.fork (leaf 61026049810471) (leaf 61026049810447))) (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 105015240155303) (leaf 131403519221927))))) (.fork (.fork (.fork (leaf 105015105904807) (leaf 96218744414351)) (.fork (leaf 131403384971431) (leaf 105015105904783))) (.fork (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)) (.fork (leaf 8781505959783715651726) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1450033) (leaf 35737416622121)) (.fork (leaf 62125695688745) (leaf 35737416622097))) (.fork (.fork (leaf 62126769446959) (leaf 62125695688721)) (.fork (leaf 35737416572945) (leaf 62126769446953)))) (.fork (.fork (.fork (leaf 62125695639569) (leaf 62126769446929)) (.fork (leaf 97318524526737) (leaf 132503030849709))) (.fork (.fork (leaf 132503030849681) (leaf 132503030833297)) (.fork (leaf 8855301943827497320616) (.fork (leaf 8855301943827497287824) (leaf 1466419)))))) (.fork (.fork (.fork (.fork (leaf 63225878470707) (leaf 63225610002467)) (.fork (leaf 63225878437923) (leaf 63225878437907))) (.fork (.fork (leaf 133602945179827) (leaf 133603213615283)) (.fork (leaf 133602810945699) (.fork (leaf 133602810945683) (leaf 133603213631667))))) (.fork (.fork (.fork (leaf 133602945163427) (leaf 133602945163411)) (.fork (leaf 133603213598883) (leaf 133603213598867))) (.fork (.fork (leaf 103916265447589) (leaf 101716973625493)) (.fork (leaf 103915996881045) (.fork (leaf 134702859460773) (leaf 134702322458773)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)) (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028))) (.fork (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)) (.fork (leaf 1499191) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))))) (.fork (.fork (.fork (leaf 105015777091735) (leaf 7010591510958326464662)) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142))) (.fork (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)) (.fork (leaf 9076653868811560468630) (.fork (leaf 1515577) (leaf 35737953558569)))))) (.fork (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (leaf 66524279021593))) (.fork (.fork (leaf 94300641405253634983526424) (leaf 101717107974297)) (.fork (leaf 136901614297269) (.fork (leaf 136901614297241) (leaf 136901614280857))))) (.fork (.fork (.fork (leaf 1531963) (leaf 33539064422427)) (.fork (leaf 32439015923739) (leaf 94902964506261946789871642))) (.fork (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)) (.fork (leaf 94905178124558541550600218) (.fork (leaf 94905178115550791936065562) (leaf 103916399583387)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 105015911211163) (leaf 102816351084699)) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098))) (.fork (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)) (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)))) (.fork (.fork (.fork (leaf 1548349) (leaf 35738222026781)) (.fork (leaf 68723839311931) (leaf 68723570860061))) (.fork (.fork (leaf 68723839311901) (leaf 103916399665325)) (.fork (leaf 139100906021045) (.fork (leaf 139100906021037) (leaf 139100905971885)))))) (.fork (.fork (.fork (.fork (leaf 9298023808194401632412) (leaf 1564735)) (.fork (leaf 35738356244535) (leaf 35738356244527))) (.fork (.fork (leaf 35738356244511) (leaf 69823350956091)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))))) (.fork (.fork (.fork (leaf 69823350956063) (leaf 69823216705591)) (.fork (leaf 34638576082975) (leaf 69823216705583))) (.fork (.fork (leaf 69823216705567) (leaf 69823216672815)) (.fork (leaf 69823216672799) (.fork (leaf 69823216607263) (leaf 105015911309487)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 105015911309471) (leaf 140200551866551)) (.fork (leaf 105015911243935) (leaf 140200551866543))) (.fork (.fork (leaf 140200551866527) (leaf 105015642808479)) (.fork (leaf 140200551833775) (.fork (leaf 140200551833759) (leaf 140200551768223))))) (.fork (.fork (.fork (leaf 35738222010417) (leaf 35738222010401)) (.fork (leaf 70922862567481) (leaf 35738221944865))) (.fork (.fork (leaf 70922862567473) (leaf 96716463925156082222497824)) (.fork (leaf 96718788228421268288241712) (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)))))) (.fork (.fork (.fork (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)) (.fork (leaf 1613893) (leaf 55531042086981))) (.fork (.fork (leaf 55531042021381) (leaf 97926681079912863791333380)) (.fork (leaf 125908377215173) (.fork (leaf 125907571875973) (leaf 125908377247941))))) (.fork (.fork (.fork (leaf 125907840311429) (leaf 125908377182341)) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268))) (.fork (.fork (leaf 8412670170696942895236) (leaf 70)) (.fork (leaf 198) (.fork (leaf 4899528711) (leaf 5839052807)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)) (.fork (leaf 13893181639) (leaf 15503794375))) (.fork (.fork (leaf 13490512007) (leaf 15503843527)) (.fork (leaf 15503909063) (leaf 14430036103)))) (.fork (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 48933166964805) (leaf 48933703852103))) (.fork (.fork (leaf 57730333745223) (leaf 57729259986953)) (.fork (leaf 119310502125765) (.fork (leaf 128106595147973) (leaf 110514274869385)))))) (.fork (.fork (.fork (.fork (leaf 119311039013063) (leaf 128107132035271)) (.fork (leaf 114912455614601) (leaf 119310502125705))) (.fork (.fork (leaf 128106595147913) (leaf 74)) (.fork (leaf 202) (.fork (leaf 817072465783336024931681452042) (leaf 13893214411))))) (.fork (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (leaf 14698537163))) (.fork (.fork (leaf 15772278987) (leaf 15772377291)) (.fork (leaf 14698504331) (.fork (leaf 15772246155) (leaf 70730204155725631133859978)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 44535388921925) (leaf 51132727140427)) (.fork (leaf 44535388921869) (leaf 42336231399437))) (.fork (.fork (leaf 59929625469003) (leaf 121510062301387)) (.fork (leaf 130306155323595) (.fork (leaf 121509793849541) (leaf 112713566560397))))) (.fork (.fork (.fork (leaf 130306960629963) (leaf 121509793849485)) (.fork (leaf 8707854109071898083468) (leaf 1695823))) (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 114912858300615)))))) (.fork (.fork (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 113813078204559) (leaf 1712209))) (.fork (.fork (leaf 62128917192781) (leaf 62128917192777)) (.fork (leaf 62128917192721) (.fork (leaf 101553310987325458780586000) (leaf 132505178579089))))) (.fork (.fork (.fork (leaf 132505178546321) (leaf 8855446076609906966728)) (.fork (leaf 1728595) (leaf 63228026200147))) (.fork (.fork (leaf 63227623530515) (leaf 133605092925651)) (.fork (leaf 133605361361107) (.fork (leaf 133604958691475) (leaf 133605361377491)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133605361344659) (leaf 8043744303020015894674)) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)) (.fork (leaf 119311307530437) (.fork (leaf 117112149942421) (leaf 119311307415701))))) (.fork (.fork (.fork (leaf 121510330671253) (leaf 9003002018649834406084)) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036))) (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)) (.fork (leaf 9003002018649834291348) (.fork (leaf 1761367) (leaf 52232775721031)))))) (.fork (.fork (.fork (.fork (leaf 52232641372183) (leaf 103367511432038939215151126)) (.fork (leaf 122609976631495) (leaf 118211661586583))) (.fork (.fork (leaf 122609976533143) (leaf 135804116066455)) (.fork (leaf 9076798002144061571222) (.fork (leaf 1777753) (leaf 66526426882133))))) (.fork (.fork (.fork (leaf 66526963769431) (leaf 53332287348761)) (.fork (leaf 66526426882073) (leaf 66526963769429))) (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 66526426865689) (.fork (leaf 66526963769417) (leaf 53332287234073)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 103972048137830297584173128) (leaf 136903762043093))) (.fork (.fork (leaf 119311441764505) (leaf 136903762043033)) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649))))) (.fork (.fork (.fork (leaf 136903761928345) (leaf 8265118743802991411352)) (.fork (leaf 1794139) (leaf 52233044189259))) (.fork (.fork (leaf 51133398212635) (leaf 52232909840411)) (.fork (leaf 122610379350219) (.fork (leaf 121510733439179) (leaf 121510733373595)))))) (.fork (.fork (.fork (.fork (leaf 122610245066955) (leaf 122610245001371)) (.fork (leaf 120410684874907) (leaf 138003407790235))) (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 68725987057755) (.fork (leaf 53332555816989) (leaf 68725718605909))))) (.fork (.fork (.fork (leaf 51133398294557) (leaf 68725718605853)) (.fork (leaf 68725987057749) (leaf 53332555767837))) (.fork (.fork (leaf 53332555702301) (leaf 68725987057693)) (.fork (leaf 68725718556749) (.fork (leaf 68725718556701) (leaf 68725718491165)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139103053766869) (leaf 139103053717709)) (.fork (leaf 8265136760400524181660) (leaf 9298167940976811344028))) (.fork (.fork (leaf 9298167940976408625308) (leaf 1826911)) (.fork (leaf 53332690034775) (leaf 69825498701915)))) (.fork (.fork (.fork (leaf 53332690034719) (leaf 69825498701911)) (.fork (leaf 53332690001951) (leaf 69825498701855))) (.fork (.fork (leaf 69825364451359) (leaf 69825364418591)) (.fork (leaf 105785658228184424664186958) (.fork (leaf 105784551419033653416149022) (leaf 105785658223678075989245982)))))) (.fork (.fork (.fork (.fork (leaf 140202699612375) (leaf 140202699612319)) (.fork (leaf 140202699579551) (leaf 9371954918371161194702))) (.fork (.fork (leaf 8265145767599913156766) (leaf 9371954918370892693662)) (.fork (leaf 53332690051153) (.fork (leaf 53332690018385) (leaf 70925010329689))))) (.fork (.fork (.fork (leaf 53332690018337) (leaf 53332555800657)) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))) (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 63228831637603) (.fork (leaf 63229100073059) (leaf 63228697403427)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606435250403))) (.fork (.fork (leaf 133606166782115) (leaf 8634112179769926238370)) (.fork (leaf 1876069) (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612))))) (.fork (.fork (.fork (leaf 107598382910851810972958756) (leaf 107598678076773038304034852)) (.fork (leaf 128108474425509) (leaf 130307766132901))) (.fork (.fork (leaf 128108474179749) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)))))) (.fork (.fork (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 1892455) (leaf 61029942616135))) (.fork (.fork (leaf 61029808136231) (leaf 108203214782563847118798886)) (.fork (leaf 128108608643271) (.fork (leaf 131407277777095) (leaf 128108608413863))))) (.fork (.fork (.fork (leaf 131407143526599) (leaf 127008828350631)) (.fork (leaf 135805726941383) (leaf 131407143297191))) (.fork (.fork (leaf 135805189808295) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (.fork (leaf 66527500755045) (leaf 57731273498665)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66528037642343) (leaf 62129454243881)) (.fork (leaf 66527500754985) (leaf 66528037642341))) (.fork (.fork (leaf 62129454227497) (leaf 66527500738601)) (.fork (leaf 57731139051561) (leaf 66528037642313)))) (.fork (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 66527500509225) (leaf 136904835916005))) (.fork (.fork (leaf 136905372803303) (leaf 136905372803301)) (.fork (leaf 136904835899593) (.fork (leaf 136905372803273) (leaf 8855486620552901755048)))))) (.fork (.fork (.fork (.fork (leaf 9150666052579047833768) (leaf 59930564976683)) (.fork (leaf 61030076604459) (leaf 109412288176133265261609002))) (.fork (.fork (leaf 130307900334283) (leaf 131407411962059)) (.fork (leaf 131407411765419) (.fork (leaf 129207851638955) (leaf 9224444023324234498218))))) (.fork (.fork (.fork (leaf 1941613) (leaf 62129722712165)) (.fork (leaf 68727060930667) (leaf 68726792478821))) (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 68727060930637) (.fork (leaf 68726792429645) (leaf 139104396091627)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132507057873069) (leaf 130307900350637)) (.fork (leaf 139104127639725) (leaf 139104396091621))) (.fork (.fork (leaf 132507057823917) (leaf 139104396091597)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 139104127590573))))) (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 9298240007368016167116) (leaf 9298226494919463764140))) (.fork (.fork (leaf 1957999) (leaf 69826572574827)) (.fork (leaf 62129856929839) (.fork (leaf 69826572574823) (leaf 62129856897071)))))) (.fork (.fork (.fork (.fork (leaf 69826572574767) (leaf 69826438291503)) (.fork (leaf 140203907735787) (leaf 132507192090799))) (.fork (.fork (leaf 140203907735727) (leaf 140203773485231)) (.fork (leaf 140203773452463) (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462))))) (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946257)) (.fork (leaf 62129722695729) (leaf 111225898279995991999184976))) (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 141303419363565)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141303419347177) (leaf 141303419314353)) (.fork (leaf 8892402629997261095088) (leaf 114))) (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 7852679267)))) (.fork (.fork (.fork (leaf 7852679251) (leaf 7852679219)) (.fork (leaf 8255365235) (leaf 7986896995))) (.fork (.fork (leaf 7986896979) (leaf 7986896947)) (.fork (leaf 8255332451) (.fork (leaf 8255332435) (leaf 8255332403)))))) (.fork (.fork (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 16577896691) (leaf 16846332147))) (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (.fork (leaf 16846348531) (leaf 16577880291))))) (.fork (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (leaf 16846315731))) (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (.fork (leaf 16309182643) (leaf 75566940623010503428030642)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 68727597867123)) (.fork (leaf 66528306159717) (leaf 66528306159701))) (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 64329148571733) (.fork (leaf 139104933028083) (leaf 136905641320677))))) (.fork (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576229) (leaf 139104664576181))) (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (.fork (leaf 2023543) (leaf 69827109511283)))))) (.fork (.fork (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 69826975260775) (leaf 69826975260759))) (.fork (.fork (leaf 69826975260727) (leaf 140204444672243)) (.fork (leaf 136905775538407) (.fork (leaf 136905775538391) (leaf 136905775538359))))) (.fork (.fork (.fork (leaf 140204310421687) (leaf 135805995376823)) (.fork (leaf 135805995245751) (leaf 2039929))) (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141303956185273) (leaf 9187586568371679461560)) (.fork (leaf 2056315) (leaf 69827377979507))) (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 68727732068411) (.fork (leaf 69827243696235) (leaf 69827243696187))))) (.fork (.fork (.fork (leaf 67627683504187) (leaf 67627683373115)) (.fork (leaf 140204713140467) (leaf 139105067229419))) (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 140204578857195) (.fork (leaf 140204578857179) (leaf 140204578857147)))))) (.fork (.fork (.fork (.fork (leaf 138005018665147) (leaf 138005018534075)) (.fork (leaf 9372081034554964132026) (leaf 2072701))) (.fork (.fork (leaf 68727329366109) (leaf 114852675792889672658419804)) (.fork (leaf 114852675792889672658419772) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))))) (.fork (.fork (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)) (.fork (leaf 141304224768237) (leaf 141304224768221))) (.fork (.fork (leaf 141304224768189) (leaf 141304224719037)) (.fork (leaf 141304224653533) (.fork (leaf 141304224653501) (leaf 141304224522429)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9335178535360133824700) (leaf 2089087)) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966))) (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 141304358985967) (leaf 141304358985951))))) (.fork (.fork (.fork (leaf 141304358985919) (leaf 141304358953199)) (.fork (leaf 141304358953151) (leaf 141304358887615))) (.fork (.fork (leaf 9408965512754617893054) (leaf 2105473)) (.fork (leaf 70927023841401) (.fork (leaf 70927023841393) (leaf 70927023841377)))))) (.fork (.fork (.fork (.fork (leaf 70927023841345) (leaf 70927023808625)) (.fork (leaf 70927023808609) (leaf 70927023808577))) (.fork (.fork (leaf 70927023743073) (leaf 70927023743041)) (.fork (leaf 70927023611969) (.fork (leaf 70926889590897) (leaf 70926889590881))))) (.fork (.fork (.fork (leaf 70926889590849) (leaf 70926889525345)) (.fork (leaf 70926889525313) (leaf 70926889394241))) (.fork (.fork (leaf 70926621089889) (leaf 70926621089857)) (.fork (leaf 70926620958785) (.fork (leaf 70926084087873) (leaf 141304359002361)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141304359002353) (leaf 141304358969585)) (.fork (leaf 141304224751857) (leaf 9482770506747171700960))) (.fork (.fork (leaf 9482770506746634698944) (leaf 9482770504547611443392)) (.fork (leaf 9482761497348356702400) (leaf 3162371)))) (.fork (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3227907) (leaf 3252619))) (.fork (.fork (leaf 3293443) (leaf 3416479)) (.fork (leaf 3449251) (.fork (leaf 3482023) (leaf 3514795)))))) (.fork (.fork (.fork (.fork (leaf 3547567) (leaf 3260685)) (.fork (leaf 3326221) (leaf 3326223))) (.fork (.fork (leaf 3457297) (leaf 3227927)) (.fork (leaf 3424537) (.fork (leaf 3490073) (leaf 3522841))))) (.fork (.fork (.fork (leaf 3326235) (leaf 3375389)) (.fork (leaf 3391773) (leaf 3440925))) (.fork (.fork (leaf 3490077) (leaf 3522845)) (.fork (leaf 3359007) (.fork (leaf 3408159) (leaf 3490079)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3522847) (leaf 3178789)) (.fork (leaf 3309861) (leaf 3326245))) (.fork (.fork (leaf 3227943) (leaf 3326247)) (.fork (leaf 3408169) (.fork (leaf 3424553) (leaf 3457321))))) (.fork (.fork (.fork (leaf 3162411) (leaf 3195179)) (.fork (leaf 3244331) (leaf 3326251))) (.fork (.fork (leaf 3359023) (leaf 3408175)) (.fork (leaf 3457327) (.fork (leaf 3522863) (leaf 3359031)))))) (.fork (.fork (.fork (.fork (leaf 3408183) (leaf 3424567)) (.fork (leaf 3178809) (leaf 3359035))) (.fork (.fork (leaf 3391803) (leaf 3440955)) (.fork (leaf 3506491) (.fork (leaf 3522875) (leaf 3350935))))) (.fork (.fork (.fork (leaf 3375425) (leaf 3408193)) (.fork (leaf 3440961) (leaf 3473729))) (.fork (.fork (leaf 3506497) (leaf 3522881)) (.fork (leaf 3547567) (.fork (leaf 3178821) (leaf 3227973)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3260743) (leaf 3342663))) (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (.fork (leaf 3342667) (leaf 3211601))))) (.fork (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3424599) (leaf 3227993))) (.fork (.fork (leaf 3211615) (leaf 3277151)) (.fork (leaf 3318163) (.fork (leaf 3342687) (leaf 3375457)))))) (.fork (.fork (.fork (.fork (leaf 3408225) (leaf 3440993)) (.fork (leaf 3490145) (leaf 3514795))) (.fork (.fork (leaf 3539297) (leaf 3391845)) (.fork (leaf 3424613) (.fork (leaf 3539303) (leaf 3457387))))) (.fork (.fork (.fork (leaf 3285391) (leaf 3375473)) (.fork (leaf 3408241) (leaf 3441009))) (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3539313) (.fork (leaf 3252619) (leaf 3375481)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (leaf 3473785))) (.fork (.fork (leaf 3506553) (leaf 3539321)) (.fork (leaf 3187075) (.fork (leaf 3219847) (leaf 3375485))))) (.fork (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (leaf 3473789))) (.fork (.fork (leaf 3506557) (leaf 3539325)) (.fork (leaf 3359103) (.fork (leaf 3383707) (leaf 3408255)))))) (.fork (.fork (.fork (.fork (leaf 3441023) (leaf 3473791)) (.fork (leaf 3506559) (leaf 3539327))) (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 1138695) (.fork (leaf 1105931) (leaf 1138823))))) (.fork (.fork (.fork (leaf 9664782352) (leaf 10200743943)) (.fork (leaf 10201653272) (leaf 10603446279))) (.fork (.fork (leaf 10604306462) (leaf 11274616839)) (.fork (leaf 11275395112) (.fork (leaf 11543085063) (leaf 11543830572)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 11677319175) (leaf 11678048302)) (.fork (leaf 12482723847) (leaf 12483354682))) (.fork (.fork (leaf 1695879) (leaf 14227767303)) (.fork (leaf 14228185172) (leaf 15033171975)))) (.fork (.fork (.fork (leaf 15033491552) (leaf 15301640199)) (.fork (leaf 15301927012) (leaf 16643981319))) (.fork (.fork (leaf 16644104312) (leaf 16912449543)) (.fork (leaf 16912539772) (.fork (leaf 17046683655) (leaf 17046757502)))))) (.fork (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 10603446283) (leaf 10604339230))) (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179))))) (.fork (.fork (.fork (leaf 11678081070) (leaf 12482723851)) (.fork (leaf 12483387450) (leaf 1695755))) (.fork (.fork (leaf 1138767) (leaf 1695883)) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 15033171979)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15033524320) (leaf 15301640203)) (.fork (leaf 15301959780) (leaf 16643981323))) (.fork (.fork (leaf 16644137080) (leaf 16912449547)) (.fork (leaf 16912572540) (.fork (leaf 17046683659) (leaf 17046790270))))) (.fork (.fork (.fork (leaf 83572547584016) (leaf 92368640737296)) (.fork (leaf 94567664025616) (leaf 95667175669776))) (.fork (.fork (leaf 102264245534736) (leaf 13892714512)) (.fork (leaf 136349106503696) (.fork (leaf 138548129792016) (leaf 139647641436176)))))) (.fork (.fork (.fork (.fork (leaf 86871619387416) (leaf 92369177608216)) (.fork (leaf 94568200896536) (leaf 95667712540696))) (.fork (.fork (leaf 102264782405656) (leaf 10201194520)) (.fork (leaf 13892780056) (.fork (leaf 116558433779736) (leaf 123155503644696))))) (.fork (.fork (.fork (leaf 125354526933016) (leaf 136349643374616)) (.fork (leaf 138548666662936) (leaf 139648178307096))) (.fork (.fork (leaf 92369580261406) (leaf 94568603549726)) (.fork (leaf 95668115193886) (.fork (leaf 102265185058846) (leaf 10603847710)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 17] (by decide)),⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩⟩,⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩,⟨⟨(m.upC 3 0 [1, 7, 11] (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [1, 11, 35] (by decide)),⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 7, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩,⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.upC 7 0 [3, 15, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [6, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 24] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩,⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 13] (by decide)),⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 41] (by decide)),⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 26] (by decide)),⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩,⟨⟨(m.upC 11 0 [10, 15, 27] (by decide)),(m.upC 11 0 [10, 27, 43] (by decide))⟩,⟨(m.upC 11 0 [9, 3, 43] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 15] (by decide)),(m.upC 11 1 [10, 9, 3] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 14, 44] (by decide))⟩,⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 28] (by decide)),⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))⟩,⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))⟩,⟨(m.upC 13 0 [12, 9, 45] (by decide)),⟨(m.upC 13 0 [12, 29, 45] (by decide)),(m.upC 13 0 [9, 5, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 13 0 [9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),(m.upC 14 0 [12, 10, 6] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.upC 14 0 [10, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 12, 6] (by decide)),⟨(m.upC 14 1 [15, 12, 30] (by decide)),(m.upC 14 1 [15, 12, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 31] (by decide)),⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))⟩,⟨(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide)),⟨(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 0, 48] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 24, 0] (by decide)),⟨(m.upC 16 1 [20, 24, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [19, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 25] (by decide)),⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.upC 18 0 [19, 16, 22] (by decide)),⟨(m.upC 18 0 [19, 16, 26] (by decide)),(m.upC 18 0 [19, 22, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 18 0 [19, 26, 50] (by decide)),(m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))⟩,⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [22, 26, 50] (by decide)),⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.sepC 20 (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [22, 28, 52] (by decide)),⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 16, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [22, 28, 52] (by decide)),⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 17] (by decide)),(m.upC 21 1 [20, 23, 29] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 23, 53] (by decide)),(m.upC 21 1 [20, 17, 29] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 5] (by decide)),⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [20, 29, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 21 1 [20, 5, 53] (by decide)),(m.upC 21 1 [23, 17, 29] (by decide))⟩,⟨(m.upC 21 1 [23, 17, 5] (by decide)),(m.upC 21 1 [23, 17, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [23, 29, 53] (by decide)),(m.upC 21 1 [23, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [17, 29, 5] (by decide)),⟨(m.upC 21 1 [17, 29, 53] (by decide)),(m.upC 21 1 [29, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),⟨(m.upC 22 0 [23, 20, 18] (by decide)),(m.upC 22 0 [23, 20, 54] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 22 0 [23, 18, 54] (by decide)),(m.upC 22 0 [20, 18, 6] (by decide))⟩,⟨(m.upC 22 0 [20, 18, 54] (by decide)),(m.upC 22 0 [20, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),⟨(m.upC 22 1 [23, 18, 30] (by decide)),(m.upC 22 1 [23, 18, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [20, 18, 30] (by decide)),(m.upC 22 1 [20, 18, 6] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.upC 22 1 [20, 30, 6] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 19, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 55] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [19, 31, 7] (by decide)),(m.upC 23 0 [19, 31, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [19, 7, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩,⟨(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide)),⟨(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [26, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 16, 56] (by decide)),⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [27, 29, 17] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩,⟨(m.upC 25 1 [29, 17, 9] (by decide)),⟨(m.upC 25 1 [29, 17, 57] (by decide)),(m.upC 25 1 [17, 9, 57] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.sepC 26 (by decide)),⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 26 1 [27, 30, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 31, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 0 [31, 19, 11] (by decide)),(m.upC 27 0 [31, 19, 59] (by decide))⟩,⟨(m.upC 27 0 [31, 11, 59] (by decide)),(m.upC 27 0 [19, 11, 59] (by decide))⟩⟩,⟨⟨(m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 59] (by decide)),⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 28 (by decide)),(m.upC 28 0 [29, 20, 12] (by decide))⟩,⟨(m.upC 28 0 [24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.upC 28 1 [29, 20, 12] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.upC 28 1 [24, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 31, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 31, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [31, 13, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 61] (by decide)),⟨(m.upC 29 1 [28, 21, 61] (by decide)),(m.upC 29 1 [25, 21, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [31, 28, 26] (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 26, 62] (by decide)),⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 26, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [26, 14, 62] (by decide)),⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 62] (by decide)),⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 31 0 [29, 27, 23] (by decide)),(m.upC 31 0 [29, 27, 15] (by decide))⟩,⟨(m.upC 31 0 [29, 27, 63] (by decide)),(m.upC 31 0 [29, 23, 15] (by decide))⟩⟩,⟨⟨(m.upC 31 0 [29, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩,⟨(m.sepC 33 (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 39, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 44] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [38, 52] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 53] (by decide)),⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩,⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.sepC 38 (by decide))⟩⟩,⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩,⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [47, 55, 7] (by decide)),⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩,⟨(m.sepC 40 (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 41 1 [40, 43, 33] (by decide)),⟨(m.upC 41 1 [40, 33, 9] (by decide)),(m.upC 41 1 [43, 33, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 41 1 [45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 59] (by decide)),⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.upC 44 1 [36, 60, 12] (by decide))⟩⟩,⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),⟨(m.upC 45 0 [44, 47, 13] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 61] (by decide)),⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 44, 42] (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)),⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩,⟨(m.upC 47 0 [46, 45, 39] (by decide)),⟨(m.upC 47 0 [46, 43, 39] (by decide)),(m.upC 47 0 [46, 43, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 0 [46, 43, 15] (by decide)),(m.upC 47 0 [45, 43, 39] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 48 0 [49, 50, 56] (by decide)),⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩,⟨(m.sepC 49 (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 51, 17] (by decide)),(m.upC 49 1 [51, 53, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [51, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.upC 50 1 [51, 48, 34] (by decide)),⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [48, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 49, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [50, 55, 19] (by decide))⟩,⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 35, 19] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 37] (by decide)),⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 21] (by decide)),⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 52, 22] (by decide)),⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 50, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 39] (by decide))⟩,⟨(m.upC 55 0 [53, 51, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 63] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 55 1 [53, 51, 63] (by decide)),(m.upC 55 1 [51, 63, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩,⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 59 1 [63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 28] (by decide)),⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩,⟨(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩,⟨⟨(m.upC 61 0 [57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.upC 61 1 [60, 63, 53] (by decide)),(m.upC 61 1 [60, 63, 45] (by decide))⟩⟩,⟨⟨(m.upC 61 1 [60, 63, 29] (by decide)),(m.upC 61 1 [63, 57, 29] (by decide))⟩,⟨(m.upC 61 1 [63, 53, 45] (by decide)),⟨(m.upC 61 1 [63, 53, 29] (by decide)),(m.upC 61 1 [63, 45, 29] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),⟨(m.upC 62 1 [63, 60, 54] (by decide)),(m.upC 62 1 [63, 60, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 62 1 [63, 60, 30] (by decide)),(m.upC 62 1 [63, 58, 54] (by decide))⟩,⟨(m.upC 62 1 [63, 58, 30] (by decide)),(m.upC 62 1 [63, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩,⟨(m.upC 63 0 [62, 61, 59] (by decide)),⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 47, 31] (by decide)),⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 47, 31] (by decide)),⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.upC 63 1 [62, 61, 59] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 63 1 [62, 61, 55] (by decide)),(m.upC 63 1 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 1 [61, 59, 55] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))⟩⟩,⟨⟨(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide)),(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))⟩,⟨(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.bitC 0 4 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 11 (by decide)),(m.bitC 5 3 (by decide))⟩,⟨(m.bitC 5 5 (by decide)),(m.bitC 6 5 (by decide))⟩⟩,⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 10 2 (by decide))⟩,⟨(m.bitC 11 2 (by decide)),⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 12 5 (by decide)),(m.bitC 13 0 (by decide))⟩,⟨(m.bitC 13 1 (by decide)),(m.bitC 13 2 (by decide))⟩⟩,⟨⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩,⟨(m.bitC 14 0 (by decide)),⟨(m.bitC 14 1 (by decide)),(m.bitC 14 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 14 5 (by decide)),(m.bitC 17 0 (by decide))⟩,⟨(m.bitC 17 4 (by decide)),(m.bitC 17 5 (by decide))⟩⟩,⟨⟨(m.bitC 18 2 (by decide)),(m.bitC 18 5 (by decide))⟩,⟨(m.bitC 19 1 (by decide)),⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 20 0 (by decide)),(m.bitC 20 1 (by decide))⟩,⟨(m.bitC 20 2 (by decide)),(m.bitC 20 5 (by decide))⟩⟩,⟨⟨(m.bitC 22 0 (by decide)),(m.bitC 22 1 (by decide))⟩,⟨(m.bitC 22 3 (by decide)),⟨(m.bitC 22 5 (by decide)),(m.bitC 26 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩,⟨(m.bitC 27 0 (by decide)),(m.bitC 28 0 (by decide))⟩⟩,⟨⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩,⟨(m.bitC 28 4 (by decide)),⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩,⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩⟩,⟨⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩,⟨(m.conC 11 (by decide)),⟨(m.bitC 33 0 (by decide)),(m.bitC 33 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 3 (by decide)),(m.bitC 34 5 (by decide))⟩⟩,⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),⟨(m.bitC 36 5 (by decide)),(m.bitC 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 42 2 (by decide)),(m.bitC 43 2 (by decide))⟩⟩,⟨⟨(m.bitC 46 1 (by decide)),(m.bitC 46 3 (by decide))⟩,⟨(m.conC 4 (by decide)),⟨(m.bitC 46 5 (by decide)),(m.bitC 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.bitC 47 5 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),⟨(m.bitC 50 5 (by decide)),(m.bitC 52 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 3 (by decide)),(m.bitC 55 0 (by decide))⟩,⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩,⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 55 5 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩,⟨⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩,⟨(m.conC 0 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩,⟨⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩,⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩⟩,⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 0 4 1 (by decide)),⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 19 0 (by decide))⟩,⟨(m.pairC 2 1 19 0 (by decide)),⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 28 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩,⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩,⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩,⟨(m.pairC 2 1 61 0 (by decide)),⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩,⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 19 0 (by decide)),(m.pairC 4 1 19 0 (by decide))⟩,⟨(m.pairC 4 0 21 0 (by decide)),⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 28 0 (by decide))⟩,⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 38 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩,⟨(m.pairC 4 0 41 0 (by decide)),⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩,⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩,⟨(m.pairC 4 1 61 0 (by decide)),⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 19 0 (by decide))⟩,⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 28 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩,⟨(m.pairC 7 0 59 0 (by decide)),⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩,⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩,⟨(m.pairC 11 0 38 1 (by decide)),⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 19 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩,⟨(m.pairC 14 0 22 0 (by decide)),⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100441601,5100507138,9395474435,36243148804,37316890629,39464374278,43759341575,39464439816,43759407113,39464570890,43759538187,43759800332,28589718409230,46181904453647,81367350284304,151736094461969,151742536912914,327691245096979,362875617185812,327692318838805,362876690927638,362878838411287,433247582588952,433251877556249,332092513292316,340888606314525,464033908625439,340889143185440,464034445496353,393666775060514,464035519238179,94567933251620,94568470122533,367281180872742,376077273894951,499222576205864,376077810765865,393669996810282,393671070552107,499224186818604,19596021805,23354118190,27649085487,55572729905,62015180850,53959954483,62015377460,62015639605,57718050870,62013018167,195732667797561,195734815412282,230921334984763,230917037920316,477242008440893,442056560644159,477244156055616,512428528144449,459649820430402,477242006474819,512426378563652,398961164933269543421546566,55572860999,58794086472,63089053769,55033827402,58794152011,63089119308,63089512525,63086891086,34536232497912903700560,178141555494993,204530908565586,178141553659987,169343313154132,239718501879893,486040249208918,521224621297751,486039175204952,450852653797465,521227842523226,486039173369947,21745864797,25503961183,29798928481,21206896739,56109797477,59867893863,64162861161,55570829419,32174977212080062009452,208931102888045,208930563919982,490439906529391,472846644777072,490439904563313,543216462696562,208932176760947,204533591281780,208931637792885,490441517404278,486042933760119,486042931925112,490440980271225,490440978436218,481642737930363,552013629591676,34536448719079703908477,244119770468478,244119231500415,512434434576512,525629111111809,512434432610434,525628574109827,508035312357508,543222907768965,525628572143750,543220758188167,239722258862216,244120305373321,521231601340554,525629647851659,525629646016652,516831405510797,31947657358,33021399183,31410196624,31409672337,31408623762,33021464723,31947067540,31946543253,31945494678,33020809367,33020285080,33019236505,26576785562,22281818267,66311590044,67385331869,65774129310,65773605023,65772556448,67385397409,66311000226,66310475939,67384742053,67384217766,67383169191,60941766824,60940718249,56645750954,302267762492004626020765867,274910391472300,266113224183981,266113223659694,274909317206191,274909316681904,257312835670193,556419732115634,547622564827315,547622564303028,547622563254453,556418657849526,556418656276663,538822176313528,538822175264953,538817880297658,279308438048955,266113761120444,266113760596157,279307900653758,279307900129471,279307899080896,560817778692289,547623101763778,547623101239491,547623100190916,560817239724229,543220758712518,543216463745223,279309511921864,274910928015561,274910927491274,274910926442699,279308974526668,279308972953805,270508584964302,270504289997007,560818852565200,556420268658897,556420268134610,556420267086035,560818315170004,560818314645717,560818313597142,552017925607639,552013630640344,4107749085576597722,30507002302834934255472677865918683,379611858025047785011482845,25962752060549764298613802255945951,3723878398533908715133967536353,33649887875507965694179,275657520292919820109484260,295012731564574974149791974,2525699939344351588941450088680,25962752021863400147132925538177257,218841106616742743149580524,27451673835331179581679,295005647204103767823323378,251482546378130106297258233,30506011840789485172599468301488378,25962752021863695240977312612389115,311907879299243541086212349,23909610725211147211006,2416152832,4026765570,6174249219,10469216516,36780085510,38390698248,40538181898,44833149196,3490025742,4026896656,7248122130,11543089428,37853958422,38390829336,41612054810,45907022108,129757137703197,120959970414878,129756063437087,129756062912800,402469848453409,411265941475618,398071264547107,398071264022820,411266478346533,402469311058214,402469310533927,411265404080424,411265403556137,391706724319651455163306282,31289353326164871090475,33650536567599693697324,33650680682787769553197,394124871286943072905269550,33945864629959086248239,200133935993136,186939257491761,472847183614258,481643276636467,468448598135092,481643813507381,481642737668406,226526510551351,235322603573560,222127925072185,508035851194682,516831944216891,503637265715516,508035312226622,25962752060549764190503219527389504,2525699939344351588937154498881,25962752060549764262585005237047619,110874169669,86178107718,379619974628471217820340552,305892768649057683332469066,257527913381994995692802380,276870726549865660946780494,3179184782133857213496648733009,111947911507,110876397908,20203726429766389912307142815322458,295012141304800008190693723,461828554846805744978694493,473913975381508598435877214,2476177510334555939557612818783,3723878398829110705291095970145,4169536812676609600694601388387,2476177510334592010144664064356,116241895781,116243075431,3733781910583041524623104545129,301056917940763964056211819,3793203039553154290014651683180,36750364204313750999406,461828554846805749273661808,295010370147117758516138354,278084965896596592349352308,19797493857452180194914308276294006,33650536567599694778743,31288614639056880046457,102823137659,102286266749,113023684990,102284235135,110874038656,2436495720376259463441191375233,297423793991242605182685570,28042366043830084112772,229723062631056051436032389,102284431750,3773395991840173693419877044615,696981374102783336584288512231770890441096,113021522313,110337495434,696979375635865440794415236090395668844940,478750269027835068952154509,102285480335,112486027664,696981373615926277934134157719443315626387,308304126367774272855937429,113022505366,27747218134252147839384,3783299521305122794240196153753,308303240906006947791933852,470287788290532664729211294,105505984927,470277161668759962972721568,67797605706495997883648211980384342436,301058836672367999631790501,301055294375075096216506792,3070244840157428127491185906089,24015571433298488652639064568369578,302266581756288517379789227,3723877189608053071708579172781,3763492480381354750471275680179,10304702164991478401066422056653238,111948763575,301056475002715806500065722,10304702166201142054406405964435902,37192671763905632932288,111950074305,3783299521305122734857978089922,284130628156466261864092099,3525797111177821447951515521476,37634727005355653272005,301050276302176920407773638,114095002055,284125610047548079492993481,3723878399419406515654096589258,308303240906033340366393804,1881880445346907620353327534541,101211345358,3179184781248341435960600039888,2079960525695456527984223687121,2525695103050705262467712061907,302259054529800367040696788,34536232493505190302166,2436495720376259463441191571927,2466273982050450724810612576728,36749283289814641971675,302259202175839138057359837,308303240906033336071000542,308303093296051949375623647,37634654943360616010208,114094805473,696981374102783336584288512231770889916899,37192671561568915329509,37488324078818037895658,37193104116044647141871,3733781915305984538622387294704,3793203039553154298817187156465,3109780340941191454815375233522,2357267558304590876233798455795,308312391481982579375968756,301058836456188620449812982,250274653576205597506572793,4594126867935236605,3773395991840173693417729036798,106042855935]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 474693317733989519492677689525678786829902908279804464947636553100246027838792513406526565917901131890473758125719524541880441129441004870331314720597162004040259819028174501226632323983344321271530490268403182035793113193972723705175462917579964643293429325485987944914686014217547253980774178464761626030302555462115716316452950647362856981192392438083209949559906393391855847397197832058053782015619806077320516004361241838962017124105523237495691439211917190481674787625031688618745595599004861557105731906741477729401530836402584834040108187727448368217315775862135007486851411358594469781227862745853464663892668977828939901650104186359819294806431478617519948718958865878095651413307637800349024683759496973335544632069748924565758120908206359866247118981704857731113014609491360257124428156964356061928351404632684394696406792613179590489746055150002451925214903489563447975086364416939273059501949217911703287240744792090374486048582277248146951936850971467853926956645125815395547587241623671310852245476394767878742071470949526272162099685434528422028766218714032714148634817217307649487389277011009342380108134746267946300579365654000783664834993377615404873409341814103624221716263124247269826554880237488708716232240297512325516972223170481172359033454866680509553065899699980713472814480005434465011162206299704980116779096882004642090891513943197660702864096724133292629562280916749840615799923029588710862161305669275090861387213556930542714644842867276124266123301757639103537335644001361366687287598322566891573359049608059951443698343527378567809738667946150507184172548794873041498819724353655648390814616416350675386288030631001171233855772575326624112845012952520694575574974878529351504082821883687807972882715084628607773392125791865692961858222183041736011798477486890796072665424300436191221958633388679035504748316324842959286137513250176872762111105278543651884409108778347521235410960526608177776361360441576990037625372071207273710569322146094091994799062800253073555445583578849729983088752719776020321689844090469010042602637838418330314245139472577119686081879807750770659324905238361989675998171695053121896463875717484030359908422781898534656739159867987150757074987784050242655869457775746289976808012076682277773101057650047463584866181182048578362117606455508060804913884603070046160269759288982805168482803484608870518404930226020817400945892983366090285785175528114494587525506331607887919485455024312980372278386422602743999722915840024947304793888648549623575585315426488877816198596869563293274745575746346266404347132895242583918844420264112153659876061494091133148462822746686171584069367682378121291414478368341527867872957181025640196209205975160326382090373278798715167417103722943118939040013478532584871475018162691221258916598737049004600838069917252615357155312480280464579905879425356587052159019197227669068104424121482372327310250708774710910846729497661420364039880255488326510096372027132880603857242119202631347101470035209132050689090514053277976568516115669948294270689736703275064678496352634839275595491908638701585365276674539632248471148801141000561950310947573405064834662453720079134712250554645028988064803121895596184335519379068950068261046519243668313539911986963283312419760825670295386232623402044920658254914506808897452897786848436433310597032254047063083397919444188830473534795044203897480122352885935297172912884970625594092539419852420156602054998074466981746112143145523985209727755237754676015327050645573545576717653546280347151313463519990852103814616827542237246805659802261808433727707350420222487104737721149314059138625707874680154780755508988101788032423299207676965532353012604220979841414613665823982473463813825175947791043562316295293991591854303462536938281946135852683975719932876927565753271322913665395254058641727088766633383806084861912524764025784859997783712893467567035624576142792791726084212135555084477712387529596343882192902879409743629094182457928612774834911910869667493332593311462008119146438963668927956426302874536050550343844582740819940234694637345308370343381796645345671606432852021283373820805548445080304418273487689420700029501426185319440242069034278678337425396813614941451576517433503210752072744449738206293254231064298464454102574194804675269969313871569672710936817853191967018316606679136579296842165045572505928086676712503179178252377165466077977640962)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [70456386216624323759461067773664432642,3729382946277003782,111946928648,86177124873,115170382353,2773248033166826051060619678226,461828554846790351815905812,3367340786149004507199608328725,24177890131257704209623073411109400,37635916008439206875676,30992789678531565876414272769593885,30992789678531565930457468298039838,30830530399284500837729454481379871,30830520495764186554687255288386080,479948568225676996370371106,4288379048182891887777912721961,70452816175774495827795735522111001134,101210690095,479958604479581744309408307,70457359891139638563532955323616924214,250275687007998150288773687,110873776696,3733781910583005487027845075514,308312981777792938081489467,30506011848043778176258150432543294,461828407164757958756635203,302259497341767518455140932,301058836672297609680687685,22716853402797709424417319644860999,3783299521304960605267365433930,2416735828444972180940004954699,295005647204108173386584652,114097164877,4209150892753042071183292895822,31073919316944844212372974356173392,115168154193,3119720129029576518541408604755,37635771961429442105941,2047375332365407694500056957029573159162454,253228318989209752806616308309103350364,2545513032866859723422497837662,2436488466673677722497690833503,2416709232076940659091446305380,696978715322273227601225813210044405650021,691534197451419366315262964140858274222695,195868859424670205243167336,227305210955793596409877101,303466651661380148934578798,3723877189608053071699988222575,101209379440,3723878398533908723922275439218,3723878398533908688737902826101,116242879094,29856974740725743914825768682164868,28558900523671824005096054492926597,1862074615562820714623477650054,22717170333583424735482398665904775,3763492480676610742045980365448,297422908529501671078990473,28558900509164714133691705498047117,3783299521305122776637540635280,3783299521305122741453168022161,102283252370,3773352469772257303688145932947,2436495720376259463445486867092,162182611182995848227488859443142824600,19797682029174297879332137772880541,23041728506161468258095874416710307,30506011840789780536692826153063076,85080734083956028483959120700346536614,3367345621852282965716307153575,116929364535008975707415477950439360918134113735342,25962752021863695313052498836361903,2337458098053444064108645585584,2050258428559816692712701465269,2931643918988356115240303334070,250275687008068527623017143,2436488466673677724694029636280,253892933046530587658666959617190630073,102821302970,696982703330828645146361929322973008728766,20446719135282225513140867481080514,3783299521305122770042350047943,2080014525801965732134944946546010033033928,301049685988345562901713609,3763492480381408725488492253898,31289353326164871647947,2337511298759113074572677255889,218839483087098071665021651,25962752089563983969367094224261845,213351479155282403686396023352931914461,25962752021863695313034906650448606,3763492480381300654490599133919,3763492480381300654491941311200,30506011840789780536712618435154657,113021063906,86177518307,3763492480381408776077034001161,769333010381210951019510550708879232634109133750965038,2386998669363005811079865733940,30551104963943677268801,36749337333016075899760,769333010381210951019510550708879232634115738068489073,3109852885197285618142229107570,422945295273027780616965027938045485610132071751698022503919031249,33588938105376699823949706722874327,2416735827854622320787358094296,9318342221475877499578375274647198363087674675366420452320,20446719128026307826839021700420586,23131806274336776462950908005347823271514919469944616563020557454094111217377329714175]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 30995035587525362090222477676404918083030070801533794646718324895127044608491056772118463859877961579700881743887138704206043824756236978092567687214406551268257880270207862589709556657139129211956250510940255714360346373434547662559889790010101118739498456752813793048311418763320361973138304495584594933020051400936488528178200589620492741165936285777240948068083440929716888914631928574713475650196880826107869197298228777838780711589410024119476489108122488251634510623673465530604157352500813743403168415606982752015800445015901645522139748446818470002630225956593245207365974595131317747167115246447584586448117339073648521300876534022851264240432526978872727596478018439193793196167806745628789730353049545637872060090530665317196505546556545401781005524829512748547624254796417651167989028512883933299092680641865091478607273017579113970790305220345175515544553775429094023952562664353921391639213664378081833610281453411949793383380295570516079229101295576312774089832989619705220125128907847600838358300107576364401799919233013134373878612494768386687904180108375820999434149860754417099550389681187158531546568126333493708401385311105269296393983662128413757908855484569264058099167222606679794550885609827657028682633253425557676236060374819954993833056770263809182261957896734687482591915623541011706765051094136532171451699762145733163816712212289896070697537581908949892142478627965966404171562207376739723699151346901857985201833097495110025450536931498637378525224435222923373483663193411251093854789638222879908665463787850067397595902329204578993974417781044149736944427073521074231782935736224510039216262801046947024518915990567242270129656175094967425606362344935282451071945637391393329716984187401306118828483169027430925517941988380014020712161549397828808244091662048340176731079108736157374756162204939505920434935741954929396433888650525433431716749141654059367788654795438319044855863952640240386240296167438726888996413220906900268680076192224218519078203333030401944127929582447788025836048463970982246633757739730567864365937946688820118862409074569432832410526690157725368631282500919275704625045224885272181823505684571853746055302718648026242027997765754549906642295696440510980299408440672508731736420606704945439910078804416994265950897995541086454576372067195930305862653988653713221007400072671810789383770334840895579764724967132402691772650267585013313575167500506094907150719414713783753302920441290278203100147176561518972444387086846353781046068676598626247271572010435754075935588679103728318148265735724449192426264225763334059280992509161442364201569507540556998689869558069779796757923247553147060413685276337403335045176018162303554909449642037464272117183381529980576859121494607916182760495996898931377724203024722847013318867210011942452862469354589175792189211787297867107477418541949285211354968751878296280848087947189466541544539972841523372265532396786722908375055562872914225763044596181711484430939985818490106654161599941612019813583784024320446561541228737403005154264836426734734415620318342880136001155289819912681184264415962086478799938618982102837201883830217247664077252275510938014430244907056245979786536677790378194865910580493)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [6302376021042880159753821550822255952889611119707147899969,51628377755491844580237583527967030710678026620302862259754050,1047157852427369070296908670839877756005002600778830840395666269098970696990800849899436807278,2476177510334501825987165656199,6302292206480938026442595638244204130509514261658508104842,305885979580639835958940811,305885979562621034839184531,249913038296752521422654154128566817943,114094019822,305894981663805400258057455,113020540144,86176994545,3464721781333927448051145727386065236156208952955628476217127890490616,110873253125,86177191174,295005647186089369313842496,3793203032468739777818263033196,302259497341767517918795177,51628377755491844312617746792540332755447389003602584086156726,51628377755491844312617746792702710926511267700769099468412396,2476107384224474260752938898925,305885979634683029876970991,109799773680,461828554846790343225611761,30506011840789780320504639868671474,2416716485041508486718147040755,249922448552422044946299815446302037495,37339633152170875229689,201388427213026409498374984211182720511]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 3440523902779241620160937251349680075509970135120208059056799645213610571467101771576928463652883220183994650354392688722666674444257730462888056322625188291047599327702595863058218196322013233029389718344210731803874098475492263393678964064695222511757518641115452388380032368857084753014732938533061906126471947699449084557872197911038636609332718106061707629089225878090798498965047443844609834519360340355399707545454396047346382698178598711476936051327657048172474014386161254111787236133731058167757806797230934463479892618037244617679532658141477320883929567423672948864647983177675261982889907902800336012802339403840136641930076869996171579556526405345252532817708097161672086172779222781676357272041991235327563434277080912698989231460768604125524941203631987587501684304578664140950674260244659970085388854135361246392002836028029523552990502582755324447824039724323323768081931674438241813783076729968788783525700271321278449291716625723611971032988514206971594259886610718041120484775425574864856514570908104827884274307210526605442694670521765243529795306235855877745649680658915947091003580846160553494512798814434966438884006903904157552644693919626244254694105610649005537781946630402928243927633908667638581478720202349621101824880232206263266331140601659379110656838742330618167778555430931488875914828051973144118149076325199402109699707455569867587670741641521045887059139507218584028446440232652394283518722790687009070298607460209887321202946262470500939530620150860387880865763624870946715093150985541876037453644353708299910844418510418276089496927236211874527310254248743556739315168878336215667155272977263098474332277093119611581030735317677842542851143094313802355050862082352645602217559913545016921974443188916749813653134687843547583597186511942923471677159535686484589825366705438460868501623986947101456397143557944185611108506820270065074839232624564375721321678389952796359589910835568372037190507325968854977633695773222376681539976707488455165350329706924322279125904463938745965932713566997356790124772676838998293199831957839203438608835983767383305994336380353050484833255440692107617114661503187518365117362296436165340495652799993370313472419665731784832031507916380807930190846804989826372572356377993720481867268471066468683973161020671384578122582704079995427084101585898014370343447243439069710123320331764532757226630175211776125389631553985127500477468666993579987184555642134711265764945949453815242974253195049311740013951216638774290714026595556989291595002534980692516092841391123875159167119399619416502618072971684421111330270087909775298375418868057141640055368169619740421879894425933690975601836752635022085269272608567200662043984062572235521536523898308345347959164800053431168198437688350039428506059930789879644289355581244751749212883452663430121905497302943051622012432716657901403450998510574586953673940737383223169)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [24583548243775866126092999677253120,696967412583903376551116235834102146799106,3723878399419406482655862363651,3109852876785534289526578058757,3179184781248341435964895008264,2436488466673677744486849549833,3733781910583041515824864040513,2466199027616526871086307972836,295005647150053944082470656,116241766226,30506011840787714231125196656089050,769322779111442630180980912871604587477126037415827419,388084079850297972158830556,85080896313544063617944993504364599261,305895129976429694563031007,3464769506390290398902472146891758965560914550821374928414420174280673,34831632655246777522147,696981373615926283982748220930853237168101,111949289446,2466271563903663596975080740839,276877368242553078756579307,277819036911230694093865231928942794735,3733767407458171298338078070768,1267801733813660860311990474749,696981374102783355927101626065837685217279]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 39923058723272427128796153619052485368147591678986672038161425187151817146080021427599192299949756035452397348328428562837440910486393390574633798098660331977802998792001887578442120502841705834442799788934492290876124938980647873114079501447332977382853776948715566313635265753406243914480109815221180651568122404658581548402933084303671022381222691799382097307656374576598365715533598621507410985819917306549335816730674795504221481455268822066735703616055953093812589136129657861102743913529960643195120264257647501957971469018212971695480650338820864980106805630437638651122678306105961323791347456103279509926193524536286594209785580744284159387407832379029444011233373879157997977727440141932526037944675878345268125590805570143943031617890520353245082006289215371033588762034828428678819753390381145520228701694353740289428737073884778780079108951352734522444043971311041994488897634981576611459335576585828270512272065511302885897537891959737530314240033177638890313581208189194771496432542740923594589415189987371934388769668837774856958416130171586905635579863901604769128673253305994352634696608647726829656104043597859509560628760211483416832766212087070095196650818404889383813733592174542305037161840151432101618753598354019851440532553321466188100039645470692851824999750328696442751823309493483605274724610471790539467873312731526148516852952746387722268395046671894726833335790249303740208141207611532009615050056655610551216701062857144938813468287910524657550875400812201910768797443563788579889724315241943541061354822549558556678447405356695286425677528482787947423140935103272138373704585202253075712385411154479328734650943166122277856396926538169587452999874376248576008967097684711173512906987294737508424301010622732836978689186760609520259736888040213600294456197175239722254906604368985748412397572248442339907143024812658518567608761266344973666246516558481886055044461658860170235907319092443451559564233753439711668408590492359958062104259861571488770461345522040984444089107135045498048403255326248142155604264621757968055345456815939412174866045887088290934317814010008443367996839804766489923509931962088004341857457494906610439252183388374558521930229345212768059566186818748271331591463346487689105578262238106882346171054342800003829034781131476165592108260414601411711135367090953255857469061145990391239627096049384713672517824394275567270583309567066335153975304419042292678378956817929548188779109032801266413563930252079753558844601758056276830180624641677503323670034768522653346489861320660015844078660672592776169036215002960268528086265596357383083308093188991050575595437262652853201483404155893594896665389711954065697317674772225969251175518098066009693287240782054806882588786754722779463175001991038831289988473363516936948051555825372002256495956921368618739652299946052244433077082910183692664100846060340)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [83086648750900355681845256572353124353,691534197289090753966468613826046449031177,84416120145519756447639098199015987211,84415795448678549124482310457865508877,3723878399124258614864468776978,3783299521305122770042350180371,361484464525216039005657110,70456386216624325530816945786311743511,32470161148251430590489,99063207962,696973397761173752458366480077895551162396,25962752021863695096846731642181661,2047375332365407684828060050179816663685154,454574999821002989960435750,379620269776376397172643879,304682956502802060767795252,3783299521304906568672933287992,26043881735241000870702729293338687,85080896283817780883480220993607145536,10304662526724178028491843487176771,116241963120,16771543419802633422976904548427954256939882690,51628745605305293131256465472692981447002539655852292578384137,2436495720376259463439580764426,19959772940113096557003625862895884,2436495720228595412469614745869,23909826915584906828047,297423793991242611088890128,37487134778853996599572,33649779844097590302998,36601258895891119216920,20284846164662158320711406885869851,23909718829193849739549,696981373615926245292694270235690526578975,34684040540910610684196,33059484033738884520230,23041728536384761322409794609125676,4540129834176256302,23909772878986988362031,32321614270791040506161,3783299521305050712447506159922,696981373615698460698393135481845781010740,2416686261896018120985289529653,285338963446067922303621432,37191554706249824999738,102822353212,3793203037191682791817545259325,3773395996563116707419159271742,301058836672403184003356991,37486702611429177891137,459410703171527897864083779,3723878398533872701722326571334,25962752021863695313052498836494663,85080896402675740690495679971961870665,30506011840789780536690616122513738,33060384698677232179532,162181069680248259861680166990502435150,270826834600862953365215569,85080896402675740690495677771059337554,3464762923568592079968513691208992493494913297060057084099933338769747,422945697007586746081098858082962945331784814903269342132816484693,3464771153100419091149797223396729424190374381990870178820885631113558,3464748115835626727114748905509311935084196145935106445156397345577303,422944693235270431290921267263543205510278869542130305164714613080,422940876193427025596837218335937377792410070262081520569685023065,422942884865967385019773875598740926102017497111485216475646433626,422939670965385880436945085545500707804933394966021553955506395483,3464762924171316467169030448851352397551411878104299431624093058636124,422945697007586747543581777204592330348955466852088634178911770973,3464731657776627792386271647571159493787819688946602004942351133219166,3464762923568592079976186976229290984063727194394971369283408137984352,3763492480381408751883483224418,188758245818256041771140290495912909157,32174472690159777061222,32174472690159508330855,32173968282603196324200,32174472685761461819753,27451601799733551110506,34535655966782998518123,33945143970446965807468,34535655962384952007021,31583672463447323908462,31436639013189729229167,308303831273912288226482546,355432160788891122726410611,360275537912893099765471604,340930363831959589640280437,336094069753274360757033334,355439244338615427194231159,355439244482743809409620344,423142632912737698656754041,423142632894712303955417466,423138205676134613663029627,28383337897848488301542588871806593707368241283661478408786764061586921853,308303831273901293110204798,406213243949297436000262527,324003336069786156507732352,297422908529495076428683649,151133585431458815287269762,297423793973223807016081796,1257898213499540007081870236037,1257898213499503969488221247878,3763491271455481050856539724167,3723878398533908730530352503176,2476177509596668168808595822985,30911660032861337989466484223646090,35049271596843900279592537636477323,493256788495342665231178124,493257378863210619048630669,4278463445251997265129083443598,4209143638755366494641562392976,115168221585,113023031698,4169524719433412293938318612884,116242487701,104431196566,105504938391,475123491568991181428038041,106578024858,106578549147,106579532188,106580187549,107651439006,484794307758040261008234912,489619974782594029768022434,109799381411,109798922660,109798988197,109799905702,422941679662461129174889641404592391163571163312570360234096105895,422941679662461129174889641404592391163561491906013443200698456488,422941679662461129174889641404592391163544566944538838392252570025,422941679662461129174889641404592391232897014438371270257621768618,422941679662461129174889641404592391163520381344362616727454194091,422941679662461129174889641404592391163554238351095755425650219436,422941679662461129174889641404592391163556656202734984683999631789,422941679662461129174889641404592634671329859829831568620602169774,422941679662461129174889641404592391163520381344362616727454063023,422941679662461129174889641404592391163546984796178067650601982384,422941679662461129174889641404592391163520383410632157759760406961,3464738239794881570200695942386420868574244150206104037471492718369202,3464738239794881570200695942386424857069527889099789565854965415451059,3464738240598497753810674057375756745636050023866411431310005237619124,3464738239794881594150323674752238239263983068503635606689345283463605,3464771151894847711125759863415879461902021646193330464618211900823990,3464738239794881570200696076201789736292722016350482460607247211731383,422941679662461129174889641404592391163520385919389351784259426744,3464761278867503783889506933600784117798991742524581745451256760932793,3464767860885733068713675553477514347201011678303747558229226854193594,422941679662461129174889641404592715800968274436513264409607313851,3464738239794881570200695942386420868411945259295633541911117667506620,30255578934535570725309,34682797512225863113150,4863953572553267649,51628377710591225545887318870658252919317901162155133486668228,32470161148247404026310,423138205676125801732086215,1198451700629332496592531134923,16771489008522972374407112842286819687234542028,3464721778320697914752277841437416357366625203678316144861455586335184,24795342688717003561429,422940876193427025596837218335937377901375390087226506602651490777,2416697142818690463010056739290,285340734711818994744170971,3464721782338263710746506552660632623260590877772217610846708305926621,388084079742198385351596510,30506962616218127946426125511301600,2525695107773648276458404780514,4576066273292425700,2476144861072528324441068771814,3464738239794538255279850867191214852499779115269281484508650877655527,26043881732822558899625518589286888,308312981777792936201656809,3179136414621700494063995329002,30831778316589461103425851427265005,270825064199759061132024303,422941679662461126617261776075512284307105781097600471027768269296,2525699944067294602927847086577,25962752021863400147115333083208178,295011698492852656843921908,460619628919076135833967093,696981374102832883205835612903788915726840,302267467019816075650636282,1377629194593401295419422526826369738512894,85080896283773049742458534008039086591]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 789818571872964790148515382196637674533341651237208845586562809740063805146737458723051419119563496658261112336299881409367694865693209142760095544368037798332143124231170411931744764338240828587106659767014222213642235226455878654741209907655757158835812490353301475059913473105136429688984986782154188019668595692792579798567549736837097056668434831621328151372925985560701655593332030973821669953603154559633858126080185968949234639386268587473961792342759098835654539631312773476783754897646510372415422353078139228062937195741358900301496803199918993791453938914807201798404359553521853784139890370162856293522205627142288430139969301930157226195942472624001961502990775320643037198172005097557279508974570560122695128106022797998845039532283967157039883620696819993792383813369069173639328836532711518045760680061997131317503157688706112988053633679318840282809312973811311622052885925496115000121627458894288756469154446254848321306214422487412075446706009339185075599629530799243274894124345415533707476775157722546312601796460393405109341013970295374055326601102832158002837053297702206276818748139695551373344799053707543946307035763342979435663317319434896304061638228994723689600009375922198595721498820922900026421032707433457417459774980966905038599220303966160926245428626282599888122333127743383181151860778215840019707076045718666668073653979646415841985105176720617397065620347932789145380755798985823499115171821238552467303191415284048279177481940469000074394967851287013728801812195097852530624804857091011598816275823140954287091933297671053562185017047536680564096759013148168191500293587556709482081732288195160216884904641338428408852257059222597492071231035651781166093785457099720794405675115760576560257562767849927912077999173187198819416438848743727249987920744014600598759198245259634756362996141221458203170828902213964896887156820853815213210169406737547884564191636621749074001484529601189787706453627764351241955291394191779336189091580676213800811991057684004386301244093929454092562987594073336042322350817991928194876919016410813775411722480169945341740001493741498203875433355725311666328831140648726044082012210701711757644565792721296073581459839639450432805928172403044983370033822280968913510971596145374951267821298595226689297317171268215701454302966576032979812006032112808985374461739587788143812357016605983904740583986321185430673217798310533686167532899265200134000554599289603978901919077610049747768701130573379006912353437719970863139837031505892541351057584668757752490927492023455697980998312606283774066209763732009206834060760579947955561413093070566793749880915113103562548624457032252630381934975551961231755335555251087051448743445759938545066338939301278180223726589481813562842016189992673216467440247388349165157086817863123511273666904809378987721344148683745615624778134147745269405318344469255918614975567884783313618404588506120563074671037723515418035385650783765013623751229873454799334433715002283173654187289705980494310665837056576159115770184846362213673573488011745727626798159341687255123320617808206802537919021703576867531644001173871725546891951516726178154177869777446620735311573475370084526368857161948199776026340890846789268620006797996032769552579129152420779168431885113093692642174327644405961370037964065663551227734541687248640997045890471424695357174575208664158760559139815292040916264463469787927608903003307376411492438713161110390560124717528661644202139131069282416321010288409863196208512588439115746270682515864747201402460877098609087328760450815160869498343364835132394750860357554668020)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [85080896313483610685307660605618067968,2545499734240176183113789086210,35569592490168375712264,94230649353,232514868320686801664279124362773460786280102995776894125623593409476842920459,1049896470536797712518548265487,25962752089563983969364895201008145,2525624985795799388758018595348,422939670205163319671819713210296741443789472810297607830471875096,2476109802223759500195002423833,308312391481982578569746970,308312981921943310526552603,422945496802372274305349697181346397176444756338751538043156339229,26714110365535969745439,2436525944407211570107343936032,264782796933714012697238050,308303831273901288814615075,696981374102476294813105850433238800833062,1219719562930948037182160720064464384891433,411048357058066173695498795,270826835087190140470204973,15603905024176264950068011764376644803472286109893804020088415345895995655155742579249,696981374102783355927101626065837685742130,218840368692951995351570996,257527913490109977001728566,3723878398533656513547049146937,31583672470044662274618,29856974723800044570495395517995579,279289906678997778231401021,422939670965394859903004846613030151244545603808894320005050440254,163513705180270131314024230653755333183,32173968282603196488257,36306615475246240864835,27585225980556892053241344731945540,3723985993964926174641591163461,3109852882245806566348700850758,307100218566825491315857992,3109858921414632362678089488969,304674986644565520563870282,4040787420632753455921579235916,83086567542033778560863185592665512528,28383378327897068621634269386441219552768290112775092817749220593960393298,45677323562231731524274072920384882694458347559510,232516635208207957304938166665385675565272989440900381605050044159430784621143,22068380863841420033864592078936664,37045314008291889781338,297430878405763593101482587,295012731672674566862412380,29856974723800044570495395249560157,4169536812676645622885960161886,25475914766627096899847911732517471,1904769037846931837075074992589430127331402824015598460789167100794204356657191520,275662538654002191240338018,28383000808003960835733598967374321412497655518115036661762035567739968102,36455018197933184129640,1904761801062291294081046012595628949812984435112317423768281199629223028256053866,27451889966313866500716,34831632655242214120046,3179184781248089192591434488431,1904756372424455542056818516219166276343112068656445347943197014961255700665113200,230931840426270136929819250,28189921929233952086644,2218613433034261641730739706489,286547741313379242513242753,15603927253544184098773597550898612198721311720554982190581210849697701032845269441155,696981374102832883207163850541287111137928,696978715322273238481558189741706977778314,3109856503562993133419739552395,28042438110221288938125,214004663324583528757729936,227305653569584767202826898,1904774466815997451062368148718360766383625315265419165900109436473651113298401942,168822178809387606603971444087015479960,1904761801062291294081046012658488500699269664535534753666964405692042298746903193,19959772940112653781115855713049243,259947093583189105867266717,3836152894397205858900489783390719197829012126,30992789678531565876414268742539935,123626479682905264308842688850356738722,19311171596153290128352630305921702,291386101481408735602809512,34481304692310739782954165007096490,30506001937269466199600823354563243,301058541308287839143500461,307098446706524521676905136,34093618750726335109810,207960034568794951560600243,3892234614885201898028365322933,4143813095423580854,461828407020607583086942903,25962752060549764298589608973474488,168167626213903181131345639724951935675,3773395991840137655824617052860,37634727000958949563070,3423140386208717504,304682366206947704148236994,304682365954746121257392836,32617194547928806300357,3763488853161210035830299433671,232516304059174816166236888037839615650755315440521450896395469303994548918989,25962742176372263129399068762053327,10323273131373531958878941419881065943535282471914682129110,3464762925778352591142636141280249424102312100414254024710705644477144,15416493386690639870343116580035292,17525824341162468728607610947967711,304676020545159103629892321,23204334450932379557535878146890467,23909772878988867476196,696982703330798934589699265315005591984869,3464772800814148334473596502023779035900879000853344845621278484110054,3763492480381408725489834433255,3723877189608053051911195859689,2822654423304230979103673424618,36602447894566155885293,85080895838114635599865756829499792111,33059303711606328695537,2386991415807583766335438625523,84415795567505076860223833260879026933,270830820106540948193811191,3773352469772257303688146197240,83086161844304760256977487909752543996,19797493857452180447155474391046912,301049538378364176206338823,3109856504005751019983640271672,37634781048553328581433,696941492232277942986023552320022304398151,36749337333015270103880,696981374102783336583550101968689448753993,32617194543530491059018,422945697007586746081098858082962945311976565348883643105255791435,28558900518836120726619945607928652,2505892906980521313719565851511,34156845569443981601447023013927832,51628377710591225545870985316883778683050724977647598011587518,3464721778320697914750085321339809848783453823067504957021685663308736,2337458098938887726866921724866,3763492480381156539303864474563,305885979526585640750291908,295005647150023188899535814,2387032521352242679496432884680,2416735833167915194939288624073,1904773562742386080608230193924454512851978940986484991905113873046977787066227659,37635789863667294772175,262366568391698090033552337,36306507388855183973331,28558890586300848794977315641629652,297423794045288006176938965,302264220284781517201021910,391706724553847431879597015,28383135668628398156565188145634922620275423652095430587823871598716165080,127827189972884206174803080743024647264076001472935942889866074148547013758317320913984475,15603905024176375378009561016513952803661200556459308930050738064806060173274058234845,388084079850313365321620447,34979170576848733150176,37487819466748268157922,127827250703520979497232601926016102322035882370467178148185320445506531668140649180208100,25680714304861597834214,302267762492004611255802855,35049241881443712377145271124761576,615300976753017211059428764651775691267050,305893063778893483495562220,218841106670827709916257261,30830500685096632955841576960924654,295005647204103770776640495,28383000850788083662362617932325717545095593875384115445062293187977976817,270826097397764715659140083,2505882017350193135371082406901,36749301299813494135799,284125314881608709078588408,257528356446190115056557049,33797732162838648167422,2931509719957967304005251210239]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 2227476840393984182205165520554745804467824754179231947251412572879748849087196226313658388049709235049610856089457723172030097702103434026318551104310293347035785962814237556801688131238357470830955144253195534544085608974659963974894988358428390040554295381162120782480280496710261568997904128973482861132672521384559482688963247133220320010868164315495426252440192062501230830872943052733301837976533735715620512714929930871222610516053074622381174113382765668826714551587018221072014251262328051111514523966279299547581802794723027677231604813865475756747285910812955684628539589250183489140358107890431541194229882859197320319321325924888487638169073128306094075510527567464246321393443350028807338899308029967610147459987884799636375867866087320896048187123478965619747441217423568528279355312864929230050237537365026351845928517876468257319517841461164433759794588571899301649870161696771418538029850670904792737435525182117389251097574853495670610605265914605398641047905921022695285027316120594295960624102416571192263784465348352589967889147432645063329681538092683739339025932712314369636239196296638130543814661290858413265320483340252027278434242273792237768038009850832096043761521626084998375188121222176145970645762886556874754699807188521792566684082268751148240718639204312449289283815785729539690681764107696892642938437733922199372081659873629273537946388933758088645759078709263801906075603975446627647862638474409818851410771253280915399386056983902038424341508594025867410517234606116692781823606380290801519256941774205357164601207230863271864412542610155184613690981784772794963916612274326211640386445281322860716808714265431959156675951708453158924961418652759084692982876315105777604415834320819471414547406412928662682403925346046479323510700361085086021155153154212068219430149888358435166500399459784782631368951943470442190239878416155744126625645058970166317105879341397104819254076073404745752232337723085016015659299172981449320865918239741664811984851749117720866443822896660717491988728935319283525717009789113188865059366071196055413109154834685672811624962910514616414437945495990384548616891441669366849293755133305668320131880029463246982774208472724332090784719153226915160411510736355925648814682980269753053146207762229246709526617585505147949681633712445765558799487306484408231935552039753320091795365593839942466198236568077454821906680114921398562132694282744526722058451168843075361674204367814696725711395694405929460308820061890021539804316056005860340582558427676948564247890791552408356806399567723452915398035547422635237625122996988882887328566675605445531959291553738819410730638987330827883790426470183736652333439520305130315789274313484563560609273310813680412746798540199639800211369645099636567641093913898200935809520357060006466013654038549114242165882508766986684676387227820037164325460949576918594901498496160571603885117452072329459975236360923078752844965682145776960647965083600848433669975517676667476909768633054977670162543765805638262931621132795544945494077948873319698951179686773054176735663882398951186421406260662693463766312360020789717015462549195158854128677372447288420250238092554842059152227067096694698988486301403807838467616545944374882783563376963731874313853738527224472990544916555656377439193098880440464192809521273292374845651567572459708576172086635700864739222601036298576136272019853526430203743320635403307659991876677757110883556629931841804409237920402790131685884517359619011078298744697137364275769994530167455972)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [357850307612056555664677888,3723878398533872664338930375682,3367337155682124784364033809412,22717170344465970757331703403486214,28383405287843735772274064053456306572398963749921933209960930955920055304,25962752021863400147132925269548083,24015373314535170207209913720806453,297422908529501671079779383,25962128094038823589387852846210166,478752777568851908727479421,3723878398533602450560311925886,769333741132051394542452592602078833700048724627987598,308312833285020260097531024,270830671523630291931274385,33060384707474399075474,1260165177169609706096111527340017896493736958324055189,27894846130026611874967,3644650234838800546445638769817,3763492480380742148762907876506,28189921856644709293215,475123491568997776618757281,3723878398533818590357076352164,3644784427818549221708359277735,33797822254624552361129,276871759909884328860097706,10142403264407387631154403240320174,2931567749578026543114636860592,20284826335851861729320266833140915,3882326258719940343936451812537,227305210955813386277002426,19148456740462739556785849406528701,32616690140372225662143,5709682301696517132684382637595283649372757189,36602375751210209680596,422942885233811207772622809715259633263204057831728494979283066069,33945143977044304174294,270824768637645866464058583,37488324131594596031709,680645826161727554313344410589044968660190,4594082886394813663,3927605124642086112,51652612997558112591073,3464749760938204302039948295808441366014112071519654352123744723311842,422939670205163319671641274577613344701982290214029422483462855910,31436639006588096060649,37340461887071689809130,3464721778320697914750085321339803866851824598873043481410969376038123,37634745028553745964268,301056326888280691521789168,308308554216915279507201265,308303831273890294772243698,264782501767774642820324595,454574999820965605759786229,2951402603913293970901254085878,2436495720228649453464509324535,4209143639198070324804252409080,1881896165367509749794790808825,3723877189607999037300553325818,28383270460127782635296429072215960677384442667351213665025696067696368891,3783298311641415384663353433340,3763488853161210071018967538942,10304553583165017636569135665093887,10304702164988674459868046803377408,8600633083084024112648552952438017,23041778053986333224013949181926658,1904773561196340970804077277824634611148458506816074005169665254744541432894102787,1904766324853439134204654437428759879994840812579665508085060409008524492423470340,10142403264408420234480365308222725,20608176124192823071773857920720134,15091123008167146522075523541245191,19960169089388443691848181800869128,84415876746671973370733302711711669513,84415795379343029543531424819310107914,249923746626636680276808676727407648011,85080734143368688331677951454622817548,85080734083947566003203784101304638733,80427868191265308566993721445680717070,85080734143412215417198796830121139471,232516304045701425855496849844293763775876335569639281235317303106828795550992,15603905025985958096615421647519656294270376115386941860533969496430406436989237632273,249922448552422045979533735536020299026,60664682252001687756168255950697324383790985523155014730849569,305892915610443749014707490,37045548195469024042276,295005056854243619468123429,37339633152170874707240,3464769508398962867416300889545566634101750610094610370091823919963436,15603905024176706702282356094026371629054043844598109462010519481169226843671267024176,5709671416650406791040807536877792238129650994,226095842306254599969643827,15603867963470372080310597427875978794645127706707787180884441940630831095588844379447,2268132247813176961412035648824,422945496140238417122130724981675825205410579087708595105337089339,2387032521352242677289356565820,305886274782577214113619261,28383000808003960835733601525403649157806073537539590586089753209830546751,281713808976379604833344833,37488323869906533653828,224885586339236506185407814,2080014525801965732132583763304575209905479,126291832634695676590286147842913246538,37488251812312495725900,28383337859994450511892921853515763287022092068631041247640879605807488334,461847149182795861154798928,3464730012874843880274006583435011088498089975816661782437662527757649,3070244840157428127491186433362,207960035433521264924695891,307094609207254655270034773,422945496802372276862977562510426504032893213592246822441038290263,10385851542738602978499239236574578,430393531643407235837730164,305894244640800547561446774,19797890041790804217986280237178233,34536502762275232357754,296213834703536110908841340,374785747035486605189782910,461828554846755158048349568,2525695107773648283055474548097,422939670720108760532089906682374337007822696118401773603805633923,3464769506390290398902472146891758965885551998709892052327045522169221,1399410589795486789484453142734697555500424,3783299521305050719057461845386,960849276335010646989219394831348487276977704111644048,3783298310312817347042902777234,285340734711847580704873875,232515309897620347610398301820427077690098773223048486281076498127767770930582,23041778062448813961316353404706199,379621450331966117467987352,2436525943521749829174854393241,276871169560024181851692442,305885389230764286928854428,232516303910898401510629074309022900802233755080242043536986922202211824868765,295005647258153567937764766,160191284663678515975019082395018632608,3464749760938204302039948295808441366014112058218961579168799302524322,37634727007558166060451,25962752096817538851017276697386404,270826097595949486737202598,1128508728162583775304629438693196298901246081485020585,3464769506992892156512454155438632054220171901826742363135609322511787,3464721778320697914751181715209418180908307568607256236178834514156972,696978715322124627647961772635966304951727,696978715322085037745663862721507178323376,682521274089962391061284904258912199893356712014388664,32322569069099636366777,37488252021223999970750,3179155757435102593695609920960,28383000808003157317650660077055325695230411120650896874242208348981075394,37486918810581583502789,25680894418060366618055,23319422911065019686345,275666374730075200696229322,24502408684908899884795727566806475,308312981777786339131891148,2832519253416520878227651763662,2069068336826390947311811094206119741922767,423142632894712304760724944,232516304045699780551806847027618607007958623969639005811748302418679918665170,85080896283817784868445319669868371412,3793203037191682791815397776853,5442013456989499872499655902723015591716494806,25151445730569651220407800007073239,305885831898583260891946456,232513542619168447166329657709795987393369001457251081292654932475666091646425,28383391779887784788652582533468691801029442283021900495955450351173148126,20528056748832210384516832245718499,3464769509805131831643619580382436343873104022304629421288857101311461,10304662544861459577661835069660646,213351478877943934578174558548930469357,275666523384999464892767727,276871759909884336914472435,301050276284162521898819060,301050276356224514788040182,422939670205163319671641274577612776626153539820306530593457675767,33057736388566185254392,3179184782133839161700247707130,2416716485631804297076852039163,9991425385797951215696528925125120744361401855]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 59208685420567898967738330348516468895684066230344104064911874011555285749329360593712551431120657741899023994705953735340415758472737533336099783696861945814415824981698024298085737463997232638811104112549682420646403060078553222689482052748892984017201706958841872648712327584625254786956232142806889610244053264422104817116663277145373938414529984414462475404079116922085151786132985884134150918124116455085458906340211574281709869534279887176632639990018691015203813050271871549264522563382901311676019460995197846996215712890046557969545778252101422334111952338605654961263065730061124964309665704609599479010172878103532099582868355019713061261733975574557329498122740756572155964435848240323998150335105138135973413668732208672494411536510629921158686849265899596967582169254634823309667780418550674640640429549378120242740747061904465423380192698104138205688956219768045992151601549049090741309449882219794637870273216590939105143755780242960279479973058206025501147392253738656163850705311123573128442208467096483706160055506468325967598434264470393386791270213208531765420861588644609638503227446470453194630759315310929598193863335825380328664787783381550256643723567475797070643642814550459382922475233944597963048502720693295175951702224463193702908855870622970701387508207782122303918094345264794404861893813244619708385963211039443235761242743785386686041651298452384502050137348143511712161713535846230705722669939127506449833680400172923543598847373736352663774392046952026522467116535474906123055102307999697728540498297183805530161801257090842777465307377865060687114160460095075868041161318557970354702342025097350660352886122031722703061528470454867690886513677116017515276502008602840943070089710127809832304672369454825910364330340104854664908327552052928286520702940647328086498039683483619628502341900482022276908500538746096516318764975768689974357609062835550389941030068801353966104751164290601498868507931235667363584460365359256657533031620311777524622160345393650496146742158593264871483975389654856125907817692221968454408386572857689737817815865481281101282746652684879038106806528768491217189904054534822463408932568172249019411654889841695103244023047135212378720933448426514909033171563225218587968274206110847837104907667312924591650456817296358157238951808878272967961331053535122907046652081673819512365565205050348649554783647470176033340374940359027687825119678991926964194283629604821752347024637672136723391385120862000247832092919239746432204648830726061379492420532064201559149003982025891131712305663105208709094507931048803592942251893478204324463296422429828931907249430549823892032835169089643222498793300273581810038516738491627212659548123063488424951331598000218160477836270487524314901450902539245250192150022414615370747447927076159330174219397500853653328297837364928111003195440100466326257252415601693612539963772517136161497806388658870256028512619937633576875656385977803824616914215546716902084985981030857794841223011208065718232209758179901773898060165867186591915016411039961518851777756107746761946183374847803229158078743924508181864506468459593319141216673263731529105383876820557773068511157296597366214226863145260472688998155325365902140545881334853804106410294440908564320791903628581767751894708919445016499169896037471883637650357982431897832590174320703307268444724299774765565486819599342265294056673713145188302939447074277480355824568010219593473413944656509036396463082381765555282564259086494536065738377180062121384263930380822957709646746688082593932859866386838551966611676479673310920195406785405844300967461888)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [232516745460840733591341808415146226287698710588601555676140531462361217670663,51628377710592687136765745516675380088362279195908177689681788,232516966532480749770391530067274890711405103127650642533741458466009779183487,2476107384224474260752938999680,1047158847923870715053044912639757550498929082660832499391422655764491184382253686370983649156,422939670205178286179738240961781194979012029192696714015986261981,148883920765431430105197429746164932579,28383000808004362570244665542087846156866193279274038595516355052812214256,85075865770822369042607358530655428594,3464771153100051166490290011209597014990649435076268638813782924435444,575684125500911402681816929472082983364217383668875160420653697987809305934863121044432425410473601900543]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 12775076775586337118642654947109903741065776948008644392551414792064273152108736312471431696969134655515523960762906067286800698174261520750921279986080688408788830673754351097995710830670532168933044179662567482433187341464880237215108225367298201707798857944536790525660088479062804896730662966865515914892510177364931941279713755739819076722447491277580588461581699196364672069492181078842726163100939459702261003405826223065365518184052123593275573829863310381199923216604692957176412911136774914428447509189836037932321596919953461835951512313438812137850966649366999677112764132753923466839864964247023189572208781644994133278089026839366130828537392636664025101270690753873368256853100389881945965127016910207081475279015845415023154959879263802134779986029241829155802519551093289681780844651046290288945370626336943654514015879171597953311801773773220069108941270297292913236816515301284314835852400032743373653201017219904128794026823513675366512019898693536207053108010365863002560305503950529399997333715200057350555795806809951900940285458521871865399194914862376987744040707444884218926765394991091928774261667219744415942647755807678543689953534387604943153209321037678863132508873185991510457230230865988782403750495055352874833798805165155467925899250345237277194819956864340135783528563323779999058096797548612988387196468240698107928373569514456786008752947019030895150182501679047725333560778664732843669778969086615065793411362048567638851823717863501738498199583903983037749765893729120704364066826309024038738872639806858457139818809183355008967633491623793882725010603479967584212678666359749556432666059165766117919914300787728844217606141058341258854301164826491396112271779383015933304606341311286360319498319499269271166512821678385284411586951899539836559881232992482872614755108032926265476596545397180615617657569074000709442722968329078604439620531920875710924568210595087930179336001451715045517427609290636113995200057035806471702660155069566294356513655577350552840548639973573049411612910423928570050259231546099696863442081278657741870219496119421769539306776705305175628235762228078028409932542973214820110337885160645144153530286964818696634894341529578974525011859563070118759437034416374851146906647802697872035781160479617736695452900620086096895899938091018380881411927272536680200948586567014826977066954850766977131589604332826957589199800334375322008392055732545723994430009123274540380727782204254190293571595169083986201974441229437513327760157890724782672678555373426563015219814321011306858276787320066840975698105565382778114626453015153655451914890052205370121564106487527041943809785051297617603241086096506161354271527371697711804909914488164041578720939056651020317500771564613373078819965076989165954643530137460430943735767955620683961755505117134825215169040188231435910855238536166647956275462952)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [30830500685095895032000235791360034,3763488853161210035821708484645,4278471909355921905637561999399,769322778442371272233942803508253888164488174134206504,3464769507796679955682881679681245490956910758476750596165022902034474,3464769509805033692061512325900782788918346901525992001597306280255532,15603719709787537375228866139769293707521097043644916957969898884505675707088147456048,28558900518836120726630940724338738,127827554252940653515644078938502217373266999603457400698674189806243452485548029363789882,163513705180270131314024237252435714107,10304583293725960377582953639682110,170826163384637491978709303207789994048,302259202175839142352953409,2060145020667439529546261635138,224886916450593578097123396,1792746345847420716211414245446,3464721778320697914751912466044417185979584749126765148948048125009993,2466271563903627561574280110155,3070244840157428127488770416733,1904777178815557791925013314246360871761388337737682860407312595886035941387575392,232516856279780502373599121074278302224163138043223538533008113095825354039446,307093872184388361979371703,232516856279773917944178120171713967098064923493216325498129940910734486446386,36601366995458328404279,15165889773484202179731425827804059083551285563,28383405307589589592795180319469851435608469599795207669328480723257958717,104453505264342919999652928331995965790957219219575141426429156857541709947657142177124550941727727943,301050571432061099081245000,2337461726749400340256096919882,24795018356958080573772,301049538324314381729177933,29856974723800339592247008747102543,388082750513678801395589458,658863766750985332600962139141530840899928,29856974723799454220641849069543770,3723878398533872686337485447516,691528879971449522330355999681588249731422,3644650234838854613822638236001,232513542619161864746047051843544148890337193948684842754110304717167902466402,1047147903898251314609150946669381113325088410172355554430039133887039372855609268124696912259,1904769038509566904334789626975863198001903334292583238550725453109365486994235782,139579116047406914187329197901857014482057622167947,3644777174263631538324915102092,3109815400085126236027799642510,4558194811560862096,232516303910895109496932951955375773179115820660514864616552161413340381225362,24015403058946036005546125238116756,34683914569881133916565,1047147903898251314609150946671025010478381940670914139870229961049981660254704909210341286326,1812555803146926324958976582071,3783299521305122741461758976443,1053714924652580042084010682390563095941817307922833858,12283131509668894852113951908197334430840618473740507995536978495229796971081999831669086058619331,1306839162537352082585361711334026641809863,295010370147117773816504777,37339579100177643250122,4209143639198070324807473799627,270822702007711306288636364,305892768649057673128714701,249915472393949004953694201439120040399,28383391819388331496444999033025000467396421208921391469938348933195407824,25962128094038823589385652212343249,3723878398533530359980925166034,3109849250008075445639591141843,128627310138254399668458335252754284172585120604628,2080014525801965701904715870424972638724567,128624633983424574551147841604515216811064440693214,146896732600570261931059134124626911711,22717170368644487329777069427565024,84415795418924466409387167448392704481,2505875980691043282784682942947,2436495720228649482054496199140,284124281611710407660216806,168167138960651728249619930630592471528,1350402613011954167763103355187189065228783,1904750941136173995999617448702312207144777835009301067256525744124519757868311024,5244132566431004603382406075667200086600438198911469638877115498766833,5459812139768209721739742196363357131989535354291794218725944380760562,5500252059768935681431742718993886581326682620806098404077800023564787,5338492379766031842663740628471768797284859754270854969191178362069492,5244132566431004603382406075667200089927129748791962965507315726197237,5298052459765305882971740105841239351274404037637044110469522946695670,5351972353099607162561074136015278609294986776601631928801529939763703,15603719709787537375228866140063637624594501388621448958720659998332531907121182351865,5500252059768935681431742718993894557262752980596958959873198857822714,1715312117745499864144209144512116415526523662377982604086369671800191239782315729252528628220,5298052459765305882971740105841247327210444690493739275982211726090749,82577293096187434619831237238245146854407212190275032189026113089140316941388918139454779113894781438,1904750941136173995999617448702313668824821130158920247643475952396340426409386495]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 6948445083478022871453760163369781127121240859677723734826980001020489275022178482156836827320176040873567237951340340290907584470234965176711456525626773975781458347603895859796468831540794394381225267270278544590688987257409780968282038399585477141474291309909057417702520594852721650676495400847691579506278786701370957229230442010695638792168528750340228500388006377925498894645415707103443401800422648652955679831982605301783396134223340949512536652963113497106954687652399563759841940906524700380557618912598807622558355320786158227819398193855967123578397550168698694906200006154080299984396380752889354189790600828029932951412205494447026099861025926704325825507442814806660936474320926867633841488521361050252722925910097710165132874162380134983004033767926919018909912556273821555415050096748664120751955124393564017960763841614538042677599446828212451313122751704522603875024637318057500550905290861929560684028826148814309978040224436411466826907268999082368528609316002137197213164108612997472757714327130613702972679111582803731726636256624380982021807709945630024634677085973368881705919545360885314793613496917725199754178769382168920019687621674938716775425050672471618537410972366452497865048021346206614282852837759891055535790506966116635756633022440735763134427277395027139854527603242577714040539580448546006271429190431157225098198045531377057214130544347085304487595706972153935221871832493283298807327590643056757564430386560739345747659247768141260980474454331339886682386254273886458388841908468065399798811333602083497367189541035944223508777478985786311915604647298736905840800015401970571548159030399039825715960660637128746907725776195883460042731359554195222669764898805925396321281623713098368739342807067547102769174695347258829706773034472310688844439740551059077922579772825594932432639396044904089701906976230336666697155359290352396981888649304327557487048838656328689590687470779150767938560156134793911864676064900768077812334895656056384887086886490476693497130319144150558621847506183186226245558396586519556230924350208276596573402618478869017596658087551522626623389605681051998611028064427495507792765038315239643052558432665765518802789412111090698275418336890167285865204771311722589061973301804766900782962936693852092360451927537668434883668428534678157900104425489109843634863287169945531088154798140858717222581494344724087630024140442712615965240883783356374738860650192062304958505375571081806386500661157746359674919344156495412829889134809045330478648560019020462431694145006029392418151355161644286087437966600817089568387722411585367061265794010194606420248017551449855746342256302638881967259168686563061669164049083289534849882439722777684115637369843688242296240737854974730333036647504052508913751668207277841376721388262035022278094661028422357146814547849183183354630818530252428756191429219637998956509776662400399032376141228408087919576290247133515610674047509495060535721140742471733022610637995464797556625998513798248194298639215513679023895986971032950381774814288783528637634826600379135642532869369290704923208010745457035321061943831216076365769780673489822349807041)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [5298052459765305882971740105841239351274404041262788551645282735923712,1904750941136173995999617448702313669360104355785298925167629451194749584507347457,5338492379766031842663740628471775443992627303089219802796476637028866,2773165830933891100104580145674,127825671862579506177874871419802857724411857992054948049770284077384945891685503288418827,1047147903898251314609150946672673327569668312673570439795404578547941666652761171238097986092,19797493857452180357076884233921074,165508845783010271029999256279255360052,11107110622448441762810362592906628391737500213,57052284140256231302047665704220365379907058842438933756682813,164844068971185811494411300172521546305,2436487257009934314915255263810,232516856279754165461615474052008269381220957248668250194955660506673785512519,2505874770141603944893063766611,56377825827973983314516,28383405307590393356152236459217864794674618043147855009407278582091129512,3464769506792024823156579684762637301249512885352189526044391345398783]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 397946380731170504777298806915702147837484401374711050541567453596992629511368799189697064172025684242456724918661109197686956292539742246997777026648000923827675023701088935382645067339839274141911679007263430204320094641182610939309802438058050024002337185148785935040749102442224823669579205308723736051478511029810008290096426464319765786112538197322107723803328383591790004984162562524544321744134421786128384089169355306825326950070986699936312743773812480623180169317495719352296887567557719911418879624074341520011503176250362459009220167179560303977092340838546990630307252391771354738651741542577050328882886865430955497349550123684699201635833817219236540659031417931890036856115013937525098903125510915882653510905224532635470467285267494490508081030857725383424843546989236644315772994883806944501289426907028200539416909676290280405243913458632081013222848307809110758635869717774014745015938758535084268569080952280299842880942305110955861633512615078834306421285282396908827633604136177771258128121796676522558238329185448637261696070809991655852364620861598107266153602545710112604851847761579519692352259074883201716323364592769901342906838688722557507546735286080646359759491106250208216987187449387063294387864447768830836805869910527371553550512374516418819081345596635308079715246779502835580041323553521130695649793505159258426692947335662310026076870416093322842148202181819516006580797824573910257715164741393365403897300684351947035878138297203356696687034053912824542697194565533362429297803057863049474646776382076879918501688326827834704011445373806379825615939529629328419650235996967915482552163531147693867058804727773388125648532125615493155571407524858372153404107968749656580253471125241977832478317548102042234339241412188418236567634361208362519627729203274607805495854783264126211588875447028109583394558990957483977516313924652142768263312198016892803060461315422614915579591165791367855839462026087078150597359207514903106622330786704551501176678911546449587456722362266280265029122155513709514515342955134286158684344312172072823922253341967180042770782769251200326152604921360945535843405762978893641745701545905025262472348224029178069062647733322346211703054371009027084432810225021495563331088873455169298484302928592914983230461103596857673762277080836714283530489503118889741914378509487384645257094339774794616793169212546361163554295557851063867237520961023025808758493109721927016178419138795151448365216167634823745238223983739357569115497714249526447241239506928824536265295464072222990656887388131053903009326441060384776478256979219730274728680855700193084945456236960611987594037956936837411486082218310557693706384920033233851355154586463749851541020049066325198797446520054561646032714101317377668088698754227016160244180640627763693747989814357410583355062720066364584050537416838762077687275989267078)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [422945496434573342670257900203788258236029449164915432775918461952,430406665797251917004547073,299840317266700586930938883,295005647258153567938290692,218841106670827722264290310,763345969548387465799692486711748317801641656669807627,11748975853428018311570561012814244801252073850128426066164168315136510191215460719607419633574928,575682758536039513485436460989679755171594343885130643844542655515142288828589249124798315834288800441381,1198462580961709028253224444993,153834020330295243451441188205212964643049141576844,25962752060549764244564007510254734,3367337155829698736953710191829,37634654943360616015063,1047163324622289163658104390664315813269212218041824452292492373978271426200062595611512186143,8578341581464402578554099823461215261411876570018254538910511114809686745420637107637732410041692,2208736510122649265711853348190,232516745622653070141716351137395494967362301347523979300662102888979811444197,6419092502167829567558777018672026200567253607015305677917003275266245113101309677187549102076321572291264078917259221323424493647204119756741191145,232516856279773917944178105203744502287928681932394528288219797581285093713388,8578361955305792887983596697477790238437752391359680659341516418721370708965733612959802902619647]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 321456014755269163615027413323414473478104779827570500971685873747158516691479259451284267024758761136130135387597078798827400741219398005103102000728203016311735338958165913106115119456701834683952972710252872383607038318096877485935981790617767315975251944498912047713254146975955067710373316340009247138705017061331342909493327967686970066970715620729299350444823436078312987398487035740951399959092820514390614206904541956121364507904174688026393503352112352233231455511916163710653979413528976007547667534029782414227729817709973897777584109223239655404036538311070930801524554059662111221684933428799174298288940503797629850886503681505609422118271827763715982683050539458470659852868979776794313909313983589876997286232779356045896969281065828789235553394537746297005877123056691499107567023041352960907726050356768111779403615825394587815953433674230643418618353610591027023329576300643197118778979380829311261997405902334411431853215250177258929422448354711287289187760824152265307588179996456623972009652755845430725730533893674965809296426816301635183074761795621723901663232445415911505517790766697852933052698083741420520794098552355373049878360727165838191815289812029872982887712655135091909365969488211492497865926633354474793725046762392723434019530319916967058681488575929375547551108226553732841252056578334427723557200747317720835457509811437679635070419935131694514069079983936140108492770229738881529871231819156576969391728919135109497305880257122416375469920972166588513585982251243221692164093464924607647281486161768885245298158992685669068671408318033122024565428935442191126025006358850734063957458081980971816367063106456099085351827127905022293887744686275967012265662549627686145777505040080182542006483548926037385735996809973032122351458932088476994255112247595485985178346373644444196365119597850839050611851178672038782543408010868202006237716207392463686830424834710839154534557919480341088551372405781518261033437066034368286525150721066128968705639783245167402522343050902850889281006694236337369945017283619361956313443284378780441228604716452368419161646081975921266078027290523440667362169661110595762433867459551789151396993960695525695450030057504711223069012831818416160472919513782346524128765681950479810029134818423362804008679298933425447893097938823951230957786610879763539746756246057800556492927694514770082847540427421375485670161196941342948469703348571501340211418884050683785629817985617656665258094559039905787492780414031926567278528370373025590592595077999410987774295578185105041002178655898993916967183704588520521680842433790214963597716787630598123610476046549337211395667946882230800313887481879914894662781372839910251796547837661955704897352229688058467883767144000315362432558280701524082932005870143878096691237309554766494835097019984796774599061704021229361700648)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [15603719709787537375228866139769341600930019986275928616780931157000058512476838504076,20528254813193571655256284063377042,51629088920236003743927966333470246366700746718708117539825529,1916702915783829464412121803398435084117883,127825671862579506177874871416990544486505961048161281938899499295060555127444688284559228,308312980876996044913452925,25962752079892577376419072032876414,696978715322273227601225777172449145661311,25962752096824622490822376517248897,85080895838113426231216180445368461186,1904750941136173995999617448744220402334934746909693049687370900337279387369154439,1257883702847407272653900195720,85080896283817785163665322033730824073,664292329748109851069134687919590429304714,31732093114755835897739,411052931922660649335400332,28558900489820572728165951742060429,84415876746691316183847136778507495312,51110048505839757783279252783848506963562379139272586355450288486378030239811906959473907250509956225499434002334,513810151120622790387410847,27156904261108635740065,134469257745065513670484296838644696275390972831652,37635321559668350363557,232514868253286933991771981129434496959974244944845349512368758086134353799078,1904750941136173995999617448738237014721008469624873236501398947140687010801592231,257528946742000473761556392,3763492480381300654490329720745,10142403264407387216812237573334954,31436566948994058135470,696981374102753636903678039636835883296688,232516303910895109496932889095824886893886397443184965933346098594069890377650,9024387426292149115675112204876121785485342576423749035957,83086648671658897935008112876353791930,696981374102753636903678039636835883820988,3179184781838457049551477843902,579274657343784501690655370805927760746330578144090486994442528708,252580904543996712395385896879654741960,460776632242726119232105714733325327461847448583449356086278924238,29856945013239101721368796059969487,696981372966730681650517068007222308415440,3763488853161210035821440051153,1904778990827893344370838976495425118654696653101079954042071293527803526063761363,37635645818847963883476,2525622567353918361521976256469,2525695111019770718121760630742,20284291498607521620078488072300504,15603719709787537375228866139965551923668244102712056031576209410981634073592334591961,256317068218148217649932250,2218584418816050208647251273692,85858169183361952506389990578921686757033979522154753918403006407552330890567412160173164569840265183,3763492480381408787072150284256,422944492196411324973406140637682484571737670543482989942003378145,3763492480381246578311063054307,5351972353099607162561074136015278609295056110917747494448149085431781,391626850748385855130515885727412025255722324126913612424700403416286620613482843381478279575922166748341128511350943488997290722990217954101860301181049926312880449535]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 6278835734075418011018055518470619813621221534076871716763112019742696000388175516470806778815315434977304412400704262609864591336540240229987592484775492874378804822771097432991422911937329852322016680282643381661840721231906261717344113506195294529779813950935690728375724625956887546706793935609161886392632278769763288462424441474832988543385437925919887297686257911315878169884911679630855931307677974329869667865651223514220564109552781090691564373649049409805497017050315363300715027950222109801997863898396462225893394814501771453165916175037288545457777450020997206896271025498824152489980437367426458260075638833982683980834858253320453089805951716835200003870008828593938033793461116708795481289688641859958277401162349126280382180760727963238337551583208976750475332599154133125804197052637127194348138073745106965322846039521129233307298743879250247806089499840611866775719631301398799827612494726180911298928104442883976573199987946273363305063524634077987112344021543864086720494668798512807369978115014077798255696708737289102277122499733049743929529285325841890012682893910618243430130706045820039255614156151534532894367208440333825476125546181903144663247168449561607903447927840391881319665157890378345053934938910854408267945104691827831168634771033668751125514843805243300519325610019303084094039713449870915157744083193753860149820928135428538849036419670787990355373467976157034720726232271605922645882965190966697144689325655538240578152746038315308653958710234686450613626236933303648554496475495766158707814753284753549074193165340505478565218657583561727786737453479368335890549379335034022590002293522482290176824499065976659672308504535147347396074917174877473044952658668458213647563175069480080565932801831327811579141579105189971706026727901822519911057312115714362626592547445128074610272625018613961088227295741879632061421823818681960876105790094665837228172588970825072873761801160645677826042576021631258452763173076926962778047352816831856518625381063223735935342936736983992702143837771726612111465531736461536003520738145598775458853794214546707780079427327709224870842297311343794181125541333353856353780505976635397009791792553942144366328581402256952012774830439695962537854991595432651985787475724617888316488067079436215049212279433041031482011717213092790590255577706340975034946884311592934881170490005641672143010161805613116272326116033740108459521105125546693842502863153786842858078651781739802792977023733956126187941910020625309509054264913640510072485263223541782967136556849636555128152948657672130039168223029476042145989502946960918895312645726985864309427779163670920593790016486254970259569240048540173894775451545709373582781207493139891522297405857814616246440596517152567676271354380203071121712061148992950742936467047525041118622640387619465245413613005726908108951723279024032926610368150781825506010589792585638643240968453119435393349235296739314281825328349439039827827878607227878142068130588)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [15603749381511398315959223114374813468461790245944478125038541150945758201361847691331,16949807849846022768095921605087410016044853319,167502930630754756902391708598337939569,8578235628734474769278164555142536610048840470385262672066777245879913074799943676361616165906583,696967412583883564673603673563082477545624,26043574675326189664545827891849369,2912746414644901037751978458932959559466147252515181072813536758060718331458922654,304674101705382887438461151,1742361375101885261485782379924036588153057,28383418766168952731223321074845984777609850351796273171458357236195043654,1604554069186609381551642028363,14686178065182070489182916564527438,102283651416,2248670961509874850176664857702510758209889,422942885160251421811060144515388203876545970376668486581206559075,1339504276001264583296413718627334721579365,232514868293735083725363885936822389383782449482574364331067542646094610475370,36749301304219057400171,15416453767772203485967539201747311,127825671862579506177874871416990446406794268723811887942263523533909492371977508334283120,299841054757941240663943538,307103759549054094099130740,307091953344616543834384758,275659882034579010687379832,30506011848044368562140501685610873,127825671862579506177874871420004068306835871387660993069602752385253657238339482313501064,28558900523671824005078462306888073,275661800676214423111215498,232516856266274192127942068450825412144952505611741646453823215351516158142911,301050276284162521898297792,297422908529473087269972417,20121943073168304481256468979165635,31436548934595548850629,853413019676013997039695435620611340881574367674968790878476426925560058289730541410404347114195192588750,30992789678531565876379096182630863,745385576194847825272360970181831409308952672137325008,6228816243121226863909629223116287410403103902066188364247,36306489370047082703323,270826833519922070271470044,4107749086650345954,304685907909820437703207396,3464721778320697914750085455176948811805669984292286627653487288035813,37487135018548069378535,2069085621009909318230795267792193962551784,210377887775312065143253482,1742394607262568984937386479623791860787693,307094609675629017053276655,3853565497148064341124798511059831523557101336489548545097172034306015398247454357272296864613768180992859242317591292405,252573928226992393678359785033706678774,36306507388855989283319,301050128710209930880231928,12489773150332339155180026493676806509227682302,5709682307680071572554312752280455812601620991]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 11343774346841423457464617958796471771195135445642464349532871275624076874819550971613910546586152821756763107998842106712409925436839927124523430684195808813223107603093648681005637126791299140015960719839393953270624807805433089501621192141373150107657943893571526173021735981204749155693935348122832144111839572524139848979769846301230036127513343796388749688188020603445086895191389493721537284749437660732539532310055117636454275115118346711047673126061312683597420078212560021944650125971413989316541728161907589035700146091055345966027664501743581807196550782788190964301834399960711303233186876918443178467669170641576616016383707387904943185044977626609930314986533876731992177428883243296483854017515658688831442247211774024728388286869682598830479626036058602899344203710257392093917180590169872150730573376021832592145693924495820797528701428402746751358797320573740412584990374666285050393229154182128037089931536882406237757244048147700832779027345319241940962184756350103412583231047951817431571325839975861655151527490661221177898748958201628454867694769800550687083018355527169802988552542338715708222150661265866102978285153385591803234551665554286643762048541089880802718769598059605218612813013906622275980208695215740474460270192159277934231298004272757929069581001601456842422708737857529000919225423576692857382516502312722642457882803485139272212445186453790154007898904806685218940177529093437800830556171316157764943007675231539862423035532269705842815594875065005046573409162514317811952589101886976850911147701106340057759737196269859566428478289014937372361464626971826981324557080920857256541549600317173552723967206384768870768064968127219626651899966267605501981818711156958664237856175108699477429387247570423229614976598543751317554868779688444860944065377750064083465648616420544521824972765759474611406686282890134366496933783855150352276541835354918702271061761163253109267402520085179896467633643602984333030014330584387704058589333385971393903420020415354366529639399461056636549174927130337874926347113196058857269068354541104313917630181817161854167312703638261509951269429304538136144962759417240615587171511716639097606675961635527369815359517051247993452022785357100761351607438411762004165769164264352897924916877040154106446026444681104898830671640427902115930730543698410465058664452784187789424064868983786281266590679914056208785401600642891517462254304528337654911277660286470616835146407469929938758094151364285161981976713896757658381731445597325892210094081643776723735879156311455601749246926490484983643916725396550170617920109331963914025289953536477134401621622011530533519903826248078323118081723966408548839684015041212999636219383400737589541218617743076476021426943778959036547527236039355150383732519307762524172379213053315937041601542104611908738044055587779183537642546104118469546031254375287070105291873409237084858567270329245238465013229448577406841120079086556855777848594017)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [287133369458513521128449748148562962958,15173054946590217608693901331048975,1047158847680985224145722258369343588927661546185805076667562383017825254041485631166402701842,842214295965124975986908224217770776233648227061557849475145021203659129029326907532902322259244301363732,696982703574217560394166525173456816286240,1535532163401129720856393534760135969647138,257528356446190115055905315,297423793973223808626895396,168831915198010347697865837987599493672,72450228210301701258760147431847209514,20446778552776890976761374972979759,10304702164988673883365509836876336,197456389197941203038369145733866028037386611309119655453579979073268326955133064624417331,20446778557613037031151645507856951,51628672045519331568591267595349066513212590200250135389055544,459410260377588336681724473,51629088884311197372106374426835020414909972883300553684068922,51629088935201780510196412215875979053715484839984866779900475,51629088899283916271152142098102220604880113348920668603722300,51629088917242848390674277156989099829297799094452767691811389,422945496802372276862977562510426504032859356585621787730112326207,422939670867228333916806126400457085722653892807053933996544010816,37339525052583531096641,15416424043912484469564483295947330,259946208121448173377923651,28383162628575065184542478165214171992184356072367605200983190774202935876,459410260233429169751370309,425564321925098646422989382,1257880076069948437562737535559,28383418766171966524705996591869955442477659313785742596376748031552170569,3169280050826692272139925957194,3723877190198438989235613903435,1881891329073755308344841185868,10304672454427731124352693495114317,10385831759876785952599403114965582,9817855003816565987181850761931343,10142413177599551355144972179090000,28383337874811424498982847288467879020054235561990693133792240696776632913,1904773561638093185148406927539484648489903792610404050090002672630573142746507858,1904773561638093185148406927551460192906193211121515927273800527975729948418550355,1904750941136173995999617448702306360781383916460561152095934922425009241587853908,20203696703488673520364641367894613,1904750941136173995999617448702312207144777830355948317478141010375983705136343638,9817716331555491848114816317958743,253908023169185266345754480522927450712,83086648671663730686843616574586759769,83086648671663730686843616574586235482,680645826567266807663659079811692598667867,658865096222756314784053004264524372421213,127827007803206873291412868636890553407386257625329508991847132482905961098692485228440158,16414704314583192586710905811185851363873008223,470405944476082072891210755744608340277966471739446843883932133093996020293878705721715925856172873656354887978232416,3464762924773967288592890030984828788985537817799412478629874706066018,28383391779893007459911035490600121984066073790308664916570674832127994468,9817835193142076304396682053724774,1556478519206388592714859967410504308208182725752786160953391396807832834088456792266424658538,761599071410890784610498738048203393273985075045713558036205490634869811744563361955526855128572223498863,295005499630151183516183152,22717259500327315715027275578878577,2545513032424336043826134100596,3723985993964926137242087631483,15603719709787537375228866139769353579398287114809337024328024948709245343609288600216,1904750941136241399159906204844318334726235069064875487702587372318627236039010973,29858074032690735905936389759609503,20852783340498275064686309718928033,1904773562190300284529792269304618479399413986293255680438388714764798070459640493,1047162827056152443385967924854934999853841777591918849544780366830367448331000274264980597463,1047162827056152431624508726391425113900226140617800805740373722759152831327854701602902289127,70273907746766854686486292701312993356158528087227174275059635401246094285641653785356905215012285186,696981374102753636903678039636833735813891,310731423460564987855547141,1904765420117138755198876991512434598471061735202939934669368701320005027126749958,4468072241212074760,3464749758326145237637708823489800323914781732789776739363130505603873,310730538305150212678527782,29856974733472189105285962174606120,301058835699517911549029264,28383000808003157317647666921791280431364219291063430177097533471662713802,2476177510334555939558418131915,3464761276858046486080003908274078225368316611940836174422173945867213,127827189928410091699330268139783838222362204034514675803714063474144310422335933043878868,270824178756111697895533529,316484793153544084590920289814907717642543076243693793318079986639020637242419301685398726364490816566788093887032319]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 11196099455698287231058958098604347154106081213972046076199281931317250718555622683323270877525474996437508662353501158674145120000063442963414577070024322142542997617374503413309551465572064460322915541043862572616275407417365889021184325166093324510686534676965714216285048982055946337732552996280902926625368677152472052341299982535199164470861334525231070542218348357992853200522725808355566885868126645591746528407544757263072554865024888979604397656883292781417489535411982803567301894215424787127138019968963048142330141531689203314068310274386130893987755330284095802619576045820314213720816689614086294509585110661131901638854049842351761170886873127530193312611858246418797917633675489057478248124546138563004720688708623041288182489629793874281425852945894305210449936639879051695011261597710983968056389219162201314944486927572764543772364503158482099936200600091333186379181366610139767346986980392955289676177777283925222810957984829152118539441294967222638411368533505857094161803337218170654561624126274086113200765115240043998312116360776611781029336694605250245787192878349475328567734350270054923730122527684472569040381021043621333183947543795968852732520136670224912985092069746768258185539384977926134155853862486366357512763609788039189341683287242794954088083483514027895380843484721560481717616175063487892642910282777669094926655174674974731595609558339362179469788888291695136915196622223009795469346788855668528168511945100182332228031219119426150403430765404039360894412322512992918683420849355919235865792302384969030404490061305158211180609866187248326522228536730510623274525847719807824536927950722365628604867600858340767353058147458505466684564821664552438984056733075681298609730627993514539084198629049171897443132914104327423997457342865000928425331241149894921741069195879507707008927003367430290957755316791288192186356843761245216576346962490465623573614409944942741950694394642706067216544333652018016127885346730022989826625327201790049844877653451832084714963669799836941239524207761807012118678876428201729815444934431964950019642887083695274494256857875063174515519278426059793428390814179054799994123826051798027546040928454019372308281507828355214820259900957037357238344411691742397312306753102856354657307985494157227958949991396405625172083282846854570748969975567683057526894495154161633537283098362446854638001792680653524733327779612711175543462595945364705882050432349803893713029388744040919614331510262993260551943003888460438057342819183698237020640235705995869359099138747712133394339480946325478474824235183467966850986727792329488928458196176703802428537550871670081630673071499804602367427232902152575719114344721530749466395192360221204926971187226372920050606069578826518713599052462453628453854279215887463450155100930053906623214747712394103452190341337669048716199990214957038193161010609696292576283479269670098444007623672154642658692477087678479738767029608543199296967729286559062869227260053992948462433985232045120810929009482283668194510366532973197457005629405808412642860568783990827027437701424850822479443636572845358000083275699993251007772194444311288455321026964154767141564666302186272)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [28558900523671824005096063351303180,28383230041605769004766172309766045573528083986033173294488173125395459231,85080734004733911041550745019358293240,1904750941136173995999617448702313669360142470069499148477541074744861146162081017,16876708002055585573992883529362818,224884996043419553899523504,51628377710591225545881874352868647520556429097068689055722951,422945898291684050687097894362979105728450434196780959092460924362,3060849016263360839300574322801487806094555215239690346938567420082667173139656154,28383378339412988463827289639221104074356160181115437944426071772843912667,3109852884902137712962876288476,232516745460883517111591190765643678593667461657717085568493352036298706955755,696978714916565619242009948898823781756398,28383391779887784690566878684118950014477857962191372908639973386127977970,70273874270106675762129285849110843717526957010389703157072854169704477205681951386523240683329564159]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 37986967533749725126440196082585037610642048587942073054109887403540837978508568299045387977019483912849489330877376971864227882326469108885156895964746510894169377002021236580683511541776788542296734783433974082678297776321890128679740909272091557003724395228110065519168399043802377652201910940654963549136313554211969078129145881941388451756041645242753552779735465404514227441327797815753062308014336424695079256185122412237218818586269855217676471333825900581261386723476068719750937358859416082317354587830729546241113931273292200365845321739484892413974805799332033130621777675672492373303331691725523326516093964662865112401424981066366281183633550039697721644715185705674999994744155874505535010634548228622567004588928724491551486523316485081484623537924660392175156249843662049887307255618721911316485709493375896803649430610086761426997309359371617558050484358601457976299352461361038685338956540545800857297373546546222162690303491813921614612434686994667019797240034713214562571550415766773028492328435930014906378841830885911120482653761543030223045385774524940126798157626428107327208480154124796392559907552993253612712386149225345281526586210072435466894487299389508532867357773901568744970170742482750678586679657442478181136291735536675733421658312833266249147996355762729821542047522509923117099507861269446999208337968739062889981020426632325165129645950054779039342965277250539590450555786433619929203829205725369061260892862846853806057804091809282875577738368813873561650407571616893191156037561841245628201009365730813868040352948154330725903196781616443856262348224160450350258895850793827339214960329683546718348112959352580011835630452547231806660440777079127019709796385305415296751993337010140418885164207885806549219707854624172768887488699779205690200443717101013968735133909369370883770202386122636926947073960565407312547794757109724481619276335197879017767874513379609397851256453483287950170344303137914084155232918401745111591591917012847726703514685866045750498573634458711931673784563328470782668249268885997008702681135406068947800406799392580777339324975445685131918716443471237235507536761630012697314001143316445156060571600483862658014724635935369316088848813559222248656857664066157701957845889791709462147560718178750696249772928768351587945691457398971758543971979512042871280619384445611457372972952656741272734367225089723215724017947184428404017093317876442961335013573905491781712665904700527343564265951591138325171809349440742208202319070659303428127512418610848254631218712596644493296284410414295293051552109133151520075907283263809089338607500403870196113837136542928695113490013556459162026880055092647009683123761155412814085038400891283509844708560059443575623930769594443202343165703694272763075719765880267292392516004955207082660240843530702654228379493268866815775776757160832196878420617321557595916159543029212384872)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [28383378321313443454305186227545800860446546930241627152221118347730660990,12283131509668894852113951908197334430840618464763600098870013846369639235018476985185927122824916,2505815526725352307935418331046,2505891689494709887342454058924,80427868191265308566957683848541908919,20446778557612594255219891671805882,6302292200999905462143783490340411072514921322969245331412,3723878398533872721526152507350,232515310072892911038023884606605775139377519611789579744902890852208209735639,232516303856975216162607089578202467181208313171254697819404138530609929564121,276871759909884330202279898,2416720116099134423836301504478,299846662081871844285001695,259947093583189105867468768,1663987281216199845492444409827,299846662856438196119318502,207960035577636455148040167,2416686261896018120989047173096,1904774467699313143664088683317350503342540276207293256667169732704326483174141931,210378477620868030871777260,307098446130153936842043373,301049538378357577257627630,3464762922362603819259398583904945651730963083617557790857383186968560,1904778086533655233903394569954559400084466522641792168796722426559662170861121535]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 112605297335760336620238261476294528140655430092640446469247261331250597427115524824487958453049489128773822063792039641018361865328651699068565821989953380543705492956283802991338520595350360669268852340592608204954042198609151730439132909078709728075929708197469640992829719072532863931223974493923123605906908617841014343449204453263843263079236666093833718716635662938707338434005718379463748758844839772363619521992960395434269250151153456349679064043960785439948665492035429893343587096585896786851229366094288236895476379154050838698214478700118772248808257896851132097462432675606025249130121942051796538224182864441343183262942214342233730062344045426388441689922540460472652854105028187020724498095020967463781542312708777684088600093957066279195465292277611493072277547700353297036258336397049647858749341814639256862339597827338820159175680705811898690430726670572901789048513535457614836056033239045509265688030488397091024304946610531325854793537174999450333288203489941058362449824566910955750377760385960114335976139041338525430290475789668476723837514521630660646458218042618609033194314432824491562524736801129560310538873407489843308878141089014303827916236119143580877910698664176033176521939534772951569003092223623565076323151307562164844374929392606152566359351496296674592458733802107081608652147884934825274339571481020272440457895031785733570203119139735008121845269568809060506868196884107430606054535889431665161612606969590249448061039131215168252528419157163153982457816293788701669705270357052611095463595560144312128540082786131636421236853909717743377065603696744274414556179741430873707796551636827408852804906316660458728435453696137905940774397082843490273741286811499110374872567376127066766115067539882743718642057875496757508214579204266298336692569732181368651843261435990393140151411924026725805643244961021170177608183931776897542489206989246074352435202727800559299399573527337937882822183654105039160542605669497558675621674699148606824372029326309169389061898158399263015423944666610873000720673402318491397828096293503995160911292500487403179471640731115680665697352817628697085104251880652895602651036044483372775375229654497289964290607406365839561124081834272592736392408069238101565955813888164884580301604724272688165238268173444445691337914457890203690465631774267817169738553082492044802556515907219581820358789802410413535910005064015826004378615907829330317289878011906945447560543249013469284679073558912764435923301122023544062615268319819210375713015303003789756373179905144860917797672527306464722849588717037682650586780561257858743346193925540694150105925935116851066898492196733686526821427971607031310869165960158423675830432329752028041717604520760274913931227035666362089668412635056616214139839733675527875358890752215324215304626851194803480753608557706753016058321075150703147344483002998470016006444341880231205299953)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [299847253152257350917992452,301050276302181319259107345,165507384894864844945265952432606916628,224884997610687617656729621,422940675326105637593408559479751370401815305854757216833132998679,305894243776030252389773341,3464769504380833104083932668448439232963957181955082358401142841323550,12282972604449131225085983961421597332293120692818073124284960280686037695881210503543452854333475,422945496140238416025870687066459299308566336238553489175976259620,3783299521305122776650426036264,2080014525801965701908995551081076813115434,8578235628734474769278164555142539899450894477882958556881376349541941837210136114618335540490342,6302292200999905462140459690154440499535740148072863150191,299841055046171616815657072,36601366804141156053106,232515751609401351747521114415973408172137378540182371830088049828325747503229,232516855888782281035060788474975155644303710312470449037369232031802737995903,37339579102378276302977,23041778053986332737620790573936770,3723878398533872699523302994051,302259497341767516307959940,301049243176385011509768326,297423793991242609478185096,52912683309087479815611485178188047441562912350466522312234590264331814285845218157606829717292791631576778453209,3723878398533656513543022620940,28383000842560560900282507436705633043092126153346878461803607996301750542,696981373615817341632513648589788972855626,207956492793932798521291090,127827189972871540641939292322437067014516259714966861316257110942581692545669391524475265,51629137924163754798804209862397923677461538474913288241983924,127827189972871540089368187584707507336170018210391709623303315979335819722514633801511383,38633397601747158665591593052562373353350160083966037352748102683489858620384920910864888727627393764383400047075,5709671396707443228045703959955864164760170984,2822658050523853139839573471722,3289416302592263458431201530440256770703948284068147764898105356366319,316484793153512723788526346582878773186533201555415285267532468492936400816600536891815537428076371369987640824476159]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 24953588667143076658513047932125742534090262141295780337618289796304131260532300072155545436688331589078006785525647807579373331606416221598197111853388605596605555236085943747457929169339715858220589663189258101453750222643697821416763935260962157933118785467541032834767909325922452847376625871884528980009857711611747171697054828519778692913242960450990882609471651348070989542501530675218438230132340950918374918587389832158473706536802783824221247470538012285322121585392703110166761145119784377121534608509347346615705139870259945435637915304390992036379110299937436816510485835989992728195821668368968042575900687094514060478833312784989004523502651990043621733855192711568409404308387632481384728371014199088405756741903281220392414370817292845381326763575200890059658034175736369020917700210568825501736991783657852597907199700769035553430960108892432207937580485458410104831155297471680973430339791187169978260372985794952118520965310143136219994346222049289675063692177579065114653225567493464885184502971227235515001978441920260195152662207004764192789567940499776475222784875513298022447054289888993496990508863149810238905349932132317630495019851493690883425221830979235440620918409433035518971591893718295378927146149906906677493622857322937444793573434542296553751676135756048059491252935376071088561848012023930332999985682190768785330635013620733317339003892490324592837635605553201111270237223565194453627598862866064809635181161858425843518408701158922676870904832403809224294120307930864522678394652089100403862815284835412969198404136319797183759923872997339802454274452052001329432696444881771901039569567561799545770412114947220872907889134486519514113465084807060832721203313303581909436635498222675185920754261632098156057050422215415841806723115553501925644423756723395170733882170876481373256369067389865772906963294201954339979993928554086268474805997067423506093573161638063642878499266111167132433977960970649193463237512038487371497169931824560282897284775437243770613743281548339676143788550650999328060718080881107565196735317307068779401891739982563029860788022660256352533385016144554369197188607415172207765719376889854410844971568479996375420402173992460641957755933431528530435036758132289014502322926587700294598096773829880097770858655438141665319886424721948801467535959299979398014911640222111147315058274512286302883863867927433674744039945123085050793903752049442987532946768563003156403123850539439638789773394619185325854547126572898341083411900537373058235785670313369192653121885658977017243840903121288934077080453431047589340302682969960873266897414288160155962953149516998152556597615022354973556942111554561050343374165220488688562456866821989240378118580032521550205393998798299952226435346329987799367914037611174931853767519933204281677275814083188275215138400401021003191015885036797898683631497271001258133113154888121428028978800071952001976980784738594307355351977140)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [3723878398533818643129607959153,114733454310287781233566183637665365503833002554017,51629137924163754798804209862073286244082639943570237489591169,23319422840687685448579,379619974628471217819825033,422945897874818325173396841688249611990799228950641841655891538884,1047163324622170581703216918541742278725900869072147912982236140851905048928433054138646836223]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 153632730098217257555031815039670467373638436633398818098285330106861780725836071212133864558733511233739620560381618805989485443389069376384186268986653086491162663619810613343428638130460970519042129601422917255440620198276840441443486538504987641847049263866747888021270903987883149452807693763534575239273755228184557835486728975878094942533096471863600660972750413999331167019199960387801717562484754073534134551107933328949616481069950324566809933625095658985819133217516155788457154153998734978024832158502078063082101396364974331728277758482749249390191462274762655113612410404455009316515038373606292188686509211463695625503342723461966946120059535857499273647645513443933887117823170026956591165342600690622454761330185700283295201140467363310270688720091000536576756463599479369749981496897009678607863332454570510029278826763098223915016035378626625215462011757041994718530274325190906859975086762534306177926949971530171716482829560761003021395943578136882461456225464147593728656225036427625386871284449595733628936716333818495585561859422669091952481249704941791360409814394916879075546685744909810769957499489456551011368170968039582889397296647153025598083967282789243789184761006717114936627422381232886988146529444284945378560732189219133192466226723782740194947136632579654654996155950643913330684025031921478198683781292268247457948444754377284531559923734821251059495498136891513171766607817396421365242442230849275468339253748797261682595792498397888705643667672516908113411601478097828616200428673998434463007792132684556519288084216949631209314573180060409129743655137488725353564259762399943510021227108203195836868657303923680895732175022284884297927398508210657793853206801165646561760644289130829634928490037147506835502112223140282044622958022833736091131731401842860126759465926635552208874232496152717609073330622454929035684365810510245776292599308090152530005779530995859380401478449404288662952078206880958604974602742138173186273141451316681618928521634376585484652032763684270255716672885069341567907997449523297986784433105718908189638120922588127402686047019597741166400402593148168392341459482073923000536282894126937156702453632777467932669330843294364618621409952636307556354855647014014573384300155634882391242660827087052355659806187907286823122870679383189419405117562747845586963770617075908399998789736133597602301766618815490252243307292258767151253783140471615056335257229851182527286581972214310149621458387272947323517763746760882817116484148345731918614723475303665368571993641218778940197080594147163974916309360352374877467120210210014714652411098501168655127379378464729879371192724672657089259420096886032058873189305091391833569120892913819972829302050986195342316281490184455288385825274050857782042225868889224039033995782188876281035834119316825871921806326596243759434612)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [388082455365773622042768424,6302385000508270849463404524178867947945366982942578881758,213349856354515998466567698872810681573,28383418756295926024862122134788844920981640424769201935541747365073302758,28383337896203586345987979951317174091051563426160373239881795426256336117,1904777181466044101581843923587408822683581964240488765941640422265181366180033794,256315592190391944733570307,31140950614475461440772,3179143669062061910571241387270,252571494337839955330280902384207967495,23285474029140240721545706242749707,28558900509164714061609924083758349,422939670205163319671641252799538616180228721805490347791856088337,1904750942903142383831624835704212014190675425374286867563532615815847500586071316,3109856503562993133414639056151,51628377710591225545876429834754097665980752904854223090267419,177062675881593832144691309206408282713386984140615682578095253558318827140923378284836137,213351479115628419907358341865291986221,4103816290599479792122311665905450514641466673,232513542619161864746047051847929323086039997922857491295019160460474888435008,207960035577636455148041537,7761595871243319678591300346493684128935195973,168166490240451015198722246513448105286,3464730012271972328607890200362626467288207826018595971444550530938186,25962752096817538851017276697523531,28383391779887784690566879415048239998996746248576749834597285217222702416,1904774467699542311440290996452796551858785680732592061277832327928922973888492885,1017791214406333026447228085247235521181757004785005913,6459128260407726143684687264734735932630915222273057340985925098822315136585185828944530511745370329034044778,1611755414727234872059421899379363935597933,289508606094098492921497707186896482069999102371218678172880450707289474512241,35340406017346007289580701561948956379742649174437662545160601588307244408,422945295886076882796578339996398283240059054100708671502420981239,4314014406414307530466394233636347214405302392990208431796339245757947,52913839297349918673063372536528546086163695943030780986123461343848607155135764033955206932710505092526222783999]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 65651641598974883668194796558268314400888133351266513986124201606213987012901663977519124893046923683888774113258021158136611338917594843956990448621129607293101396933265189187916869807227248946583850776891362002255435218688253652021581682910607049887039529003157449067975049714519365356651121997684711690230090878741911850879072608384784019545824884876384866578312178927218701406735195697446228490720909252654724029482147957328006459844044868078442921463631129139262719505460347229184324778560800392037830484122283196309057835345944815695386006815659839721937172204495295771399232394592895936909520133069455530669501091782162124760833002765603767353960232652698597629015246437546641292202439146852018303183418381746860581418428155646175249732472155187542111606461110939412101411523802979370309360705892620899871951626151280756904748356948081454176833422460829939716813051850088503010100366896733005931839864028898660551274696226140743921702781176858898416187530387132816925094519380065229364504852196440583729779888945020890721025660159244083069399036598093217645075951356519931782764169012658086848746840792201390631651496470219203457511625607213683397706910820033976549367912634160116355412399024577786677386891072266622728557476988493836838148684433259412943391164703920836703087971763928017178230885168220545054066304978056025168566903944758101480040015362977229600994307529063296241615037630030312467844244344742255837415451752856598590036973850421583480126470732316335490718297133959865276999195539746226740142941219688744195265187677073342809784071045890545266691625797361353483504976936527077265686467375746032874863535391074390906148923719341990337640957343800728760189201436860598806606830258489556865838768658980692903126071611628535509649984766157032625357613587211451942039745759934847668884249715664579789217838543771879825539198371892208459978758648078231277115524326365536130426728606689453424322786327612308876524455292531624537007291150518239960976586338034827860524665399183725836394829938619820699312638526314292727704862793129284831806028552743873236659115139256537865437256334035591267423041023520267445312354806791815098060710729142235603556510621744823477446696028271571110513332841862815541494639476949092697756958071421728368179695357689282593872905385400937876625051435666743064368180241270845840951057151804619814650356814302025314233622183682748632900724855883585192809097872926104620705252992913450502541366318914409054085461826561178537481747993187557439471084047416169344353398441411771644197299653525200918407365586925121282032661342563920777793078212659613462217303838027059627587817378283799811716240373866596460751780502748820565012815868722241056772418220413380840735306946914876713207456840433044139424228063166556088634553705800550111805421212956971568962802235757638330513088801027362410384596549502700056445645462884438139883079185740757248232)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [6302376021042211088395874837350340495282449129526019405450,27585225986601521151314490605483670,696982703249619778569240731046223442589351,270824767484555028476114650,6302292200999905462143118876312765741231933780820411463537,6302292200999905462143118876312756062741791110685527029624,3464721782539130987231699140571695888313147120964542562815980906395572,422939670720108760532089906682373849804087635144293811542706534345,1556478519935222938372693661609480075628045543059097622441005669906483894810042793836915111894,62083430270844440688338024312216639675807021065509018188178321995376621320566540025841063320426919900690881755135]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 5756058682362398404866612151945928604512249902608600617784079864456648787352138853226565689167447325780557958026573328617405382128217542533002510786818350718078069894407673281942037716771710930170614110334927705749280992962364335722147994223183162775400060712043638961470264384224078984373783871834576675897892764158981342491037283005540704281224331986578629354824064462800724469926191822181816356959484248487694924824807576120926708230351948987092887033055676340610903611032785068575130179181970010822836587764638896709290273236809638959005543331214523643897771906788235822603320366058607711217323518038116762092561403671265044699660313282234243956677275722242345504894343530228267712350938352556536060252672365805734874719936030751006909571522005289135940198678285889225992232553603340778455335633965931893698375345570522196265131940985255139335778952236227363732723401876448417375724157031953456441841623761577887932979427413376477556260339054172827516030068661170759765345699195690380728368530111746063832413270201415251460143053991442884012362682925588163193761726485775853510762510621283466620795638275469862498091176995901657773670097026957287380276229995961766294107860898698058360087526620621504595942955742497136823131775310731049706400381819234309341990422730442361207059046309062489964078145005666813773110053076142925370933672855476237328148051398936052315790796792848597416764540376254160946335015766282568176369350305256404706905797989859088642883497568796549464775624678805524600786207248462075222015057403751853615953657863492966790095521217961042633275633724878442831453456755787753672244392048888164075645838657945609943998934696466693097319027116884050319631412460284847130000987820277286245214820815340110847466194283973321246908318405537761325204298120643436149665735832130430960658302714090853568291093289147233685329578433388648526158407956809812398526080301285795322567329447899392674878369894798377266667062292687645991942282104129352183149252387447993299483774149702092108654604948004464848037350840839170159519122656832849691189399439108031275890828719284306843226993272213147783370731862979711376953500891439038928412707158892900178253497136879622171435203851393444182165868980237455905812041381665565406625916228146347563801804806078431802355275093476138602042176556918174768366946922597612030129837390712941885276787943421708102359865526943778570381181650822011268980629732126482557053219275490645431887675107174622434440155512010853270638261226768072668956220201750156134699548499411710043049951058346780035153376798202795393682663653290510502544897927097127779905944166855411031212228531516543090190805835662431901843580189425749989876857748732953958579359113891972971458803285466306898758360836929595859113713543526500204)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [422945496140238416025870687066459867305166921313872739491749214434,26043881735236867899202532417648869,769322778442371272234267440956146980315135856287332599,1904774467699245691136453618829148823166103584054362413528429427806538008426887416,10304702164988673973479291074099449,310731128745075759459645690,232516966532456060774181446245138307298179894000785478561170929682739824081155,3464771154908248880924375823033739079656167633329093006729128805579013,6302379016025868685443376720910211611153859193918114937095,3109858921119466405711731144990,276871021986040802896427297,37634745028553745447244,769322778442371272233942833270805725040972907529812307,51629137924163754977221064474311755110569551400046544729061839,277154422952923298767151708064971569618,769322778442371272233942803508253888164488174134082044,2832502324618123503888059152895]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 9617553434046189912242562144989461058150717860020918339833110467188254984439355476099090854403876307308196483264968793236087541387342880921741330807412781612331606803752053816468150928977472598214580047888832482764613649827191847321219292815231991879485394890881293036823318575209467048953620357400958722386931090423867145426958486902253244891293845967209751622388861042610129850340605923803688459065167609744475727535200860289343364340180164458636737988179532548551210029013933975531750699104157045098573246262475236856248465493499792084074787548936841519115912148321901019185928300692368282172812137958268149315773425239604371509502669375378551151238888205266574345509539760550254270938426120359875517067182839168853067974277011703365715844309031880083171993278823550380733851810561005607669632594410365723904558397996468086357197998501706080720901713457985989647193058580092664426071151678482690951910638225036214504210544850365154725153565385167824456525166136042373932395575649928751427175321948597304867041132128818882133307093549349952719241097144992199914193015444711807520236430730325228033042498542120696224900475472314347327384854951166185665066045465113185895410748336116131856955548307056039421908314510414676849729432811827694715272412472736595813349098957886856958596109345872906376729074126766188744564973825640414481125394639269459882135424114711985600818462402866785186870324778107951851852839402544966045646444056998146844446064785251954529173871416025308113896111993434499543822226494689661746539096918035871688730184592134298474298511576099782187018092116390754711990919162631477285783053357577485943550881076028297313057957031900360136893461643111789883669765708443686483604700209253548083934597283775354277512839855606715601223143193597050425814677769372425042268900136981773017497779636611993571343835838853677623178021651907266638269527387141390881553350835519564744136147496097458717980471359951410358521213708278191982386574465160556449115488643481559388658391900198445946728281584058433065437042709274540456775213302237786234633539273949548355746851835811038096343301126369281357930353673594158814023689191222264483487125033340252617451347344571100689994084892041225828231733634984707234498829380400584564240548028045696700481639884714521265049687009046824866472865516888697650966430321446252989732570020989581770018823785558220930587916971814807778807998239736767649886718013852887643838565168273517057430320104208287436457273584304862623292540492557493401559844485472950081609857805991273315008219267517211322520780628289322334218071577060785729488546620074764934506293018597603666136640169339203966802439040207080915744824175426830732906989187392648477764400115270360745308817732289511123891985090694047251400350736068251750252918437253296988197934100102611480653031600475177361335667643339768269)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [6302379018583496550772456827766660068407354478315996887554,6302379014197564342085050993859430011631410855916312902147,422945897874749481138948786360899865885587974353327830272977058445,6302307178469086253544815446431716008117515346725915507342,6302292201000173103759920276981557645698083877108270938767,6302292200999905462140460176932295172775916454882931817104,51628696565447985422813003987600970534917922500157370639760018,6302292200999905462140460177001647620269748886748301015699,51628696565447985690432838063922491208204352672775681260567188,51628696565447985422812999999673564554365540894522225204312725,51628696565447985422812999999673475404548825052922994846775958,6302379014197564374753488501069501038047074767486942362263,3464772795389947749490268457868493695744756726413183137041867529435800,6302379014198144210462203909476227212964144781610972002969,51629088884306447358002357202527092543883717659845508354456218,51628377710593417887584409638906575329536487008348873929177755,51628377710593417887584407644821103587102141765951686135691932,51628377710592687136765746846146883682756637568667131118008989,6302379020410373597436085475521266109302708252885912566430,6302379018218121141439731098215738860228283723402013751967,232513542619161864746047051843543970598727763062658821686587615249575165704864,422940675375241286834753945652495151260016197966895525134001420961,51628990819569300854286986565252455938986744081865854340217506,5284572486431730563074406598297729535613027297685499669466659643374243,5351972353099607162561074136015278612297120158741851100669418668997284,666480974092799038298308373579511368651066327428197536465569331878,232513542619161864746047051847929323086060604202255033752612176164634644888231,232513542619161864746047051843544149026467423115102569292416498095256399657640,51628377710591225545854649769429163969257986282566817145600681,232513542619161864746047051843544149091809613743322622701126641991546580155050,51628377710591225545854649769429163969257986282566817145600683,51628500406018754589039132789710061077581154937444307877935788,422940675326105639420419470512908816757195806704007233394241878701,51629088884306447134973125815455190464957547777422946816932526,51629088884306447268777597007206886300675675600394634853792431,422944893538471819270026572634592152658961397976456716027454995120,3464769504381470637196171324536147703133016116116010402555948652477106,422939670205163319671641290911167119136620196448381376502053124787,28383000808003157317632696758245135362589989495689067719007605556294859444,3464741531808479636784970479152117280471117045357812156702832135682741,51629088956153867982972236450838237729228419467518433318320822,51628377710591225545854649769429490801144393277949569785576119,422943688334938624661810702359105415550156100331600694530001517240,3464769509403299145076708131699656925801225421276460810007982914845369,422945496140238415660450665345659811453595184561277397018809907898,232513542619161864746047051843544149091814266365905657773137338225691057896123,51628500406018754812057477798441680550247806922647638486465213,769322778442371272233942803508255954434029206440426340,3763492480381300654498920676197,51628500406026427874059426627007235027905313589687724180159334,25962752094399687247816815367076720,422945697007493948764985926756372813200778639314123944969185966999,528258592013511374632689690072384761380679815718049694270008245161,422945697497988304274876116815594176781759305112379654919007681505,38633489339450412020224924347432529340936466931878069006354014753616445783654588920067369782295750573822000839679]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 306633466325758924957020541543479623087061859001478892377254791500872726619682626016893817070358238855530816810594870304859399744471716131332483351112543624046922982285871562754687143285561081449714510034526398447890102398487099075203491628437434327581060748698591608189186811874386749370462916781528608957944727235462559793357938249815363151745939330913079087890914655735861091880755417101212728806112869862602965904792129948004507799268777508953677124045393188302732658776434825658109537888339390356054604570766546003205965051815317314604843714738194617876661796688495337584102819062725269833264411577478002966756630716057113527600722206345330967943956801519738481142639224204811710967697539098448933246273233138084104519223266180584503736898458306831227673295535828284602605887064551787670029460328606770120597887004561172492944223291705448300959008104798218449255683388865089974316605364146612938828846719415156170880394961507339132709397076881820907263214871985289311162503217563373831356067771703455390044287678767319043203538179216712216259256534768800153276029968928494425177539350096007513068358547301977303751562964446481749999869831407905301569871358842311330981398827894339837223476016944776684634862182835903326661635294298639434311519556943143314467300132580016991345480670057312126945852363065829928338037407677435867484258667548761187722338414275584160383124187978041896043015844348010424597664138136596032717711768222451644048182397958420993425502481627276860867020094721874839398953315604466739004857233649466774509251041315855911578994060257792932787045022495042981462529309906494230214004708517695988456901767259826427247562387719246505797553074830241644330060267098220203084117826798229100787245217033501563000178354477067211339484142320754277654390817749757449900640366550622364144528224002672362705105505548119771368336955435150103132581143939165110667085802320091675289285898147084284656978701387573248606732323013652486089535576583157714256576391316432269832699382524120146759690292374899205334351929492671820120230757768880955946131773600240050613969827864242493337561819026806700304514512863354772585850555187289000665551694987548386573441951513253673365035371729159057866891980357765970859189254218990344447128319845533257361244370430417889796146378738690594954056284765925512564752122667222741527537769515547532091310767267945868182916763836161703987127718442423634923766707042233638944492790977222866816263503692548607719983438500915578310565267868169454816663852091676059552939139377110847373172424004644770284505783221887848550576649326891711386152769539086355946157920984700924254829616851619254256647786001104291340597837538516670270537653015499809850120392681812293584369309609719542317339846959293240567276358167794523472782129705166067012065612009233865181552715646033053533028686414341063762154962109537658561065772001940249735208737155484835848868456737920609878653031936662495977400067305749662308213101919734623577476469737788123224979090965617790513469013291809723159897990936361221786152120557875736160608914346255910)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [51629113404235100944582471475249281221602849670558135104748562,28383000808003157317632696758245113598477023292313872387665291243916770323,28383000808003157317632696758245135379207286742499024511502644108732578836,645089414847623359750293774206265812452762120413929626453366717461,653316937634229389961068620119052564977675799742097525770109762582,671417487764762656424773281127183420572104811814773341939120913431,651671433076908183918913650936495214512311981427170383578937605144,640152901175659741623828866658593760977432830367735324535497341977,646734919404944565792448743388823162997363773830269643988891778074,28383000808003157317632696758780434947028882348908085174645200265648454683,671417487764762656424773281127184394197113400951543001011322797084,646734919404944565792448743388824136622368736632302316942598781981,28383000808003157317632696758245135379207286742499024216174564153663568926,28383000808003157317632696758245135387183790740149268899384954293911993375,232513542619161864746047051843543256898649518287684433444993186313223616478240,28383000808003157317632696758245135387184358687244342989650713212554755107,156175099952382793174165254784241807405221120676497280743379500491148277479706672476535844,34156746505225290970786595963878437,301050276248127121098193958,51629113404235100944582471475249013810831244589499496318909479,10304583307029900516083010196454441,6302379014197564342085050993859430011631410855916312902698,1260270776550695651383026513171837527790980442929544248,51628377770457621078886189350902203406549911676876232315550861,422939670695588831878235663163922674450671059743760242627562093774,232516966653802155277126724362642353233159806884419683140502054080602537114831,23042055367062242984571076682071248,422945697007493946938019606325239921247326314657562917491960626386,33059411797997385596115,36749175161640532425941,422943688334938625027186111691831145091173788196388407244791659734,85080734083975371739830841334800858327,422940876193427025596837218335937377792425786297736510748956212440,422940876193427025596837218335937377792408861336261905940510325977,422940876193427025596837218335937377861761308830094337805879524570,3464761278064034749785928881177715462785620606818973468518805018688732,422945496140316239892066134119868451997509896977138130693764594915,36749301304219056389348,37339579102378276830437,302267762221753456221338854,454573966659204268369427687,276876482852898336198147304,28383418766168952731223321074845984777609850322080876525330772121917242601,2942329484193640992617147352306038559040227700905794731579702796049980820028046571,22342597011537020489569811545919211646789879855608543945567079640319180711134778801388,15603719709787537375228866140137215369488138963575617811894691154769907011960177605871,3464772796595935932374421466461386787593089229517628182856444186377460,30505942512520507894598563736075512,3464721778320697914750085455176948811805580827220097406982816088898860,3464721778320697914752643216846749083096176140609614654531228071279918,34387865828215995055447,3464771154908248880924375689207488487274715107049614401981532292955499,422939670205163319671641274577612776626153539820396620182218259842,28383418739839072008781238419317715977671074705449526281387308751063530906,4326823742584786023537666192282773117016522160,1257864355311818869322107764148,3464762922362603807286045840203139696021875852698073211086058942283198,25962603507745050016952017342152169,3464762922362603807286045840203139695534959349949358927831886365375979,3464762922362603807286045840203139695534959349949358963860683384339958,3464721778320697914750085321339803866121588520036902627551069755850234,15603949470244029934393557478350577050724565156020240342951673757737265549834726587903]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 124500033604127813210281791636477951293381432402939842086680247911985659272977476871440170946054576219603355532114374173721735190219296404489098882043543864764354028273889708859071381851593365563789279144958397029236805725967038056995962589629892266706741950831050797748905735907260403159601138342747194847269615047354996374194835224143628662340369075740594259747167225964665217707518163407145590869099536877566411862237129513870321048410356938486290461301727056624031204436860161352853132287224726780790749534684817582832960767362681457134790905770578227391829451166116760801299092911553021670718190078058140234640321883979947405410878322418174237685702691838756594795492982374150329917876549387441881334963220515957321361111839089262508236925579582215314330623994630831359110770393260051438370330131815988104836716414623374352352372874869156899177441299600601809039905777992859680474150420422465082913613190849529632752658788115932334467031497975329886273191291841613620238484106249248224162373321333117038267453540311512355209189740169666198523572802907646103965491967602129957622253477311838714619449532301861717487315945852374851387651305024822844804471303136200604814700840095423348938271748128986460247752321026777167516326708561100545237562893222297176154017951522585494469277845303657579606489125884879016195942304148805910646732560597690847604858426733247408313633910728995630394130667299302276884217008574959856750105063596256668040320011295513553770765949266795264553602246879669700248585434959663496880827902173817694876279258651097974314509570136924957913022831895732728518804388981859052160682506083367748027440968037109428433144216133615586834116023571100875910314705487138513582646784418138763112161599335123526115274009665361531540727716701699033879000542853322145070044759833585206225881401649346491732653271449791393435261761475682978763578890886169482735922329813679175335529228187388110318216256274215315202560954809237685935603106943059729067752094064685493215732015847884764628878890203492316521736620465309013712664579601286288354571759706099826411814987914277041066821081126485531335638594063213719687644405506407365263776526347083553468749156057057784685612070662390445780249778629565578176908546706736775298778695862373390279856580446465049330052387710567852950171993390126788323719024654909078495324306131212195485780559640232503870790659287550416060148297950278421505886629117423740465915289841307303068519910446341308039184469068864966084108837630027276123191621715658980681670929682083893842796945897476498780852376689238964201377686533462924122200879348365387181386773779790055946259099285754958338784365289977858424295843019383834181942443010667209336310009622427862518016474900375102546245782308242505354504829174064312565645952060793976634236981256751588291356880931469751978539796162090289706811139289917904803053987532660905691264703835520926729865300550855544298654476319769428433431952022268146860375240942973907590452492296474553960914730976380081915972279075026915062567396507275833030912075051572138956203953477804825736051820205138837114793633868515503638216558038839883215009528529830604646618558341)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [51628377710591225545854647775587497146747258278846012035350126,310731423965038532850400881,16771870052986848982499217930693102550410673778,64474454428924465145944010310200114805,189993080028248284840731247658225698133747026345252736573659003513482928470509525641641596,422945697718667662159564112419196148423993061113719575290171014781,51628623005671524557481645679271532124453171550825514737254017,3464769504380833107078184147930123263563737299251609709745323786550917,6302292200999905462140460176932310888811571445062202998449,51629088896290760917898452921215306981174632214867263108333284,1279386418809919841682761767192508082941680840015592804058946446260686933537495973970409832259,3464738240799365009346336443558950515170300172686466979452297841393476,6302379014198724029837365705677907141639233639010127494998,6752763283526606125489784041087440492705599609279049867005123268166412624150152865249295506763746090804920168,51629088884306447090360737741696836897412478048770720399114110,156175099952382793174165254784241807405221120810301751934563239340362587115596841512419218,422944692671216285069097392598934317282301760107194666415494545379,422944692818431650387718136746739622078091695434624679375868444645,28383418780981708407852382979495289192916693693938456020087570113653293030,1531978879875396116380049032555272381129995168633257513071721616987298759991908916453234884584,195469646005223102739153198535031450518611357354868927034342890152429568580886035887472617,36749301304219056881642,232516414514100995055447597336747254667662704134150965745392770856230138593272,422944692892006404683719537213299853216725079676486015110815334394,3464762922362603807286045840219477237642656152544299545191210999005180,304672625551501635699556349,422943688334938624661810702359105415470915848559140210644710506494,15603905025985516344401078121853906021067401810098921428061861205511524073960645771263]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 9700554755192873866422481115479859786850379388071036586913256920443005339132755011100849913080298905013439487794160623209600901958185802134175368726350711243159645068765296250233767072925213295710443122844483722906304254231750914443737797711129481387582209830840232219000691689622497812756601552870597214004280795523369487421797619265060890080490908264615921249774335701793551424295501536376459008952681991257043418720173043859553608510692831975447642455326137937885040603313896931544429129516532215137546358720510203581563029597467488882552661882285755530743474520043026928286620028926642949995077052554239874404752620363698254633902507599418192793349960497399528330850318635497026917845952389484678435574796144087780771444258573064834743296153721471165607959344064458731349270808341002191503999703048993376127745428006283552787002545250229989827310955395711307503115868347702835294755309728847171132070727415174576623416964174569106017542032835087955636766059906029371912286286159947510487777550712692970722327983888076340573757065578279120458996257306206457308308560657197676914950504985729775070218825273566759344992632786844675388192276785260803109284837212403796853958517882013159691262266177710479589267100711228811555151390793500746743396674965075181421918021586070803336668329564834897223834520798647229608437355851479660093630648383440572321080284754077874118086223023295256008596981505184833947132028106686776236438787813589685755767812436733691133250941633537247745698005551648504972594737312884653492782127695651539023802729603604898688957826655441816524320886732427838195606177350697226015587512993638697479612460973461081021823238736736623592836249287129609555397196342239758497703612831969519660222445275277006699501692808533493887965481215647368428533021181269556331691808751856347162582974875288207106817371894819232269614808980742745791695390682772950499574714588462955802788535202939422735050730003165555578744675293586717064403020576847331048268814885828026346969805585113577753616224585176723409074635674383568801980879384065121349810564705010578220288803401739602967589178872514125679534376417311678891935348122637541357712095370332836580544573545335456911245421571139995287388652077565745019131600030075104158774841495559413389874919076305721028347855591624165093313130795340230716360819363185211688641363914168543278211726447945306850271688186868975451987804767119342627548842825465263940360040233438723503243169515791962698108079057535176288583199751088748956491580854305671255234375308841498429193258169695343301223044720174307540281971035797586531208385653321788835570397577258353144454723864532551349726309524363099980419245497340501616196086841626515761277759877087674635890876575134929564872156274224496554818044730253624638276457076063505243334367095077242563992774871974517171353887806928539090811056246634320082009871158054641837168465576427472659412367264773721734205953349651801212091168360)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [297423793991242603572084738,28383162633512583462580806353935279085780930626502924648961565687697817605,232513542619161864746047051847928966236021149345559126920985742053686889070598,51629088959147023336247705029085124306833448166276671051055118,51628990804591831851890662072429122366115128373870014227202063,1904755467798758375523840853236543733381857996281843200732475968430298708963147800,355559865068957646209958307975214789973894927717637104110749100245337292849179,51629113404235100944582471475249013810831244751646679116988490,2912746414644901037751978458932959559466147247862883137099648809967594795713871947,310731423460564987855552590,22068380863841272622072378266533971,212697087977147413617145313459472187476,2545511825121595661113846448213,3464762923367798405184420791773200568058854330583189148192178044846171,442692354297115016565232564751711700379504526491705740933664260188,25680714168521618997342,3763492480381408793662777606240,51628377710591225545854643787578773337917624257106257304633441,51628377773450776432139878527870444730616165599408441275629666,28383162633512583462565832903928602729481714354205966657992061960716206183,1372167394162077348693837990037183735316588,244588336937365125875562251695423996013,28558900489821015503961362915049584,5709671412662073766546101329695450004703854756,3464738240799414067164403862195063022789743342181908603158444911804648,51628377710591225545854645117131297580012238170738673067147497,422939670205163319671641274577613344702022189045721330346844143850,3464721778320697914750085053496693375087482701528098147368846804271340,310731423892980938812473581,310731423965038532850401518,422942684243974002754101303392868480407794148358652192260354916591,310731128745075759459647728,51628745605305293131256467466778453171300045260258533465571569,15603882787571118977178470839326329529341813417743894214297323031530373858088788607218,310731128745075759459647731,3464772795389947749490268502480875121821440401707535578651567493923060,422945697620587947544325642343527448993268059565708447148382535925,3464772800412413787489157817047354766394075342501718001236431032205558,422945897874749480408019550836182896348046973806214747369560260858,297422760919493896913404160,51628990804591831807289171675367876034679575368163030192800174,51629113404235101078397840343130048059414264867292804880974255,51629088884306447224176106609577613654467326967466849943339463,51628377710592321761356409466901858134486151245390840285020616,28383000808003759968478066593322237037140728434571574879379464313749029375]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 5879787625947839089849879126987745516089535955929684097828805028224763114565768794248853895147643971914182818251027553441381479031530693706511311229875805589525220233145859415461680708497968420479752295383467517094002000179080475601306461371402092576001374496925018835120352322108895792462882761612893957115363588695589217005261834403447324836038671502584616483843351425257907335962524222003895275417354292755325171059320391103189290506840766943631511668410488790071120268752161405315846690882363454782032351403982087682592433108099480067971551576167325987405939727842954232538530560981092642485912125721292398386739403523699337642612822898892801289805275214059941064211520679744781872030670211661671314746183891348894275236854533271345399958871138438525301798609937524071829775886609559628366007082480021084010144564317365178334396282145411577540211339688517801942109282496121629288150903024472432822152945816626144061937046364627528196801725235960550321876355798746298068647868483411434976293408965322550502894829963299457705362272105817987578107593909493931149988928290551356535903029369169307597892813763644836351945558991437082966969174286535277145983881043386180940304545459941954937212566392606989245274787302680781463508268162986152124705443439539869608925850329750904906903228584419978628927227075902120400507649598133707778645514918260983586894973452463266722229058789114799131289471519838916221924060244144271494001733454217255393950481688917633871682508221639853421505854782342445790894333512843964284725387346556900302365658523156415288174747375216446698234169158959066723323768106181221302930794486699094152436241331779432096700458762644709024149124649399992369815781165683332278407276245096933142188325988218208907859003206922554968301962115026900498033897070392742210155251704359686073082098389677852475015679829417454662528131794198642977905246170151062541676134813342964495107371420101513107695383182706462539383004799793215027076642994840164510327470352340620713511281001984529159430294643139109647058619614750021687781628518949164919771276324954896821364387254666838305342883853842117332650291271600887952677990471084290819068979847635276105513527162641203654292198167180855291908645342887317753810234540779038400653706898926013903740199677366787012812646567976573609293766904844480743376602648255255167840191014135144835926010861801300232440671810693493835770897936372064634099532577721430149802169211871688390932584922496399505898485054117625716768720199684351625226898788260666686346161875393152791643596783848372111812551827288768641328486904343555137427310067006590641311311310494044571541975611436211686598960874103457834891490198384958501173304725039110565169638493670478457613217420728350376533978893950560916091918136897514252794781054172621313581308539944336956163206893860240092933677690693901324544105647940020534427611981175144211919816284077783487687072086935187336236016783944159993170503482530346322014047510634123229403752474745257600584710678)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [6302292201000039277509327327502668229307391498449859822110,379620269830417386161750609,85080409535702689889463579377669161563,28383378299914451188812756545883853750674924298425914579469384404287013472,232516635032899184138754101623880529925530974343825012235282084615692049367666,422939670205163319671641241889900489852209570843201868651375280806,10385831787682522525606837301986027,422939670205163319671641241889899840735874091475483964745790178031,232513542619161864746047051848294876901325671428583693645277106212211658638215,6302385000508270849463403956152504811033171258892553733000,51628475886090100734817394402885699475175395950485685064876943,373638795930586039953683389013853447342522328979468049140902022048191079170981,33832327020620519869034866661999526,51629064364377793236139004008306701383376010644505140512342970,6302367041576151327328345069273280393347425715794591269826,1904777181245323028092315320077525559092890705775203576478713816747749755134591943,6302367041576151327328345069273280393347587862977120748521,51628990819569300854292431083123190954402158075584762631603179,256942080996136223652366558369705423608794666924197327205364780292144949249005,188758245818256041771140290495912756206,127827371935028637808962921409169257602379091088124299486666138817766712089591496271610872,4715997638237005837760932453054490664762800364545811672623760890666506779035370083108457576495736743717913597,1047161830891754600931355562980025704392446460648653546319082141599939772074816895454358062079]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 1854850683839898016950294711064973787418431767052329084198361010277516003471900826887656150682201313925487145635491039638612397571683951695369511655974639662069609688587284438602387217420103769230801663870448898520252423001849371244993671920103189078074070169756074462202157172332550617162929191666345043621683497949192179218595900758227875873907456043062020286857663239027978774243094390289932828921910966126862710150684950006111260361783970607210952456564755335478198240308111788545549906495166955447467518952451657227060032138915960366062969685293428078437040012775169801362669813881618983468477356536253992512014423749382243544296794070637074366691240012233685121929922434153605930498905409177480992977835913954621112842077087277140871017677470238744521156204006076611324606063104915632590140101435598544033623496303076225976881172940310365499314686063268461775130776726754764387742358503079278438029496589059688062491575996019450753356576751204500795243354981834647733792692059760896205082335380028458859659413017396834072343130644633665579356528814507772271739940176562471316690709656882736448971330004479764399568717795805631081803513015252572054402445563978684075973309117178015130265602718635890002915429032963891394717262252762416541758783346502446761346916811914112278341546502462499249415042913714955033011508520799469175441693593249142551884281958328773321279133017900222059522720514280096613871224663545662860272055130277117013525517385634902846367873097808763821922431056167327301447799321611335792098541924717108319784674529688933949370404081911772687880555574790065742247773022092074543196480246986686093078916824775502439987287682056499523868825890759095534470120465310861437486575034774210985806945314903966346582699269711896886790974944161004351432740152115101097321620921993723889830191639948786266470244281719163438330350198384164004276184259203951791552414791881587882845996069146822823233488812277317480032855373420288717168039545021989067541288910795548118136307271785964897308549223788108423808837519635993634565184138171257804289725086405243091400537909386786368626129791408937802276018293051716415606196494663836032188204626409755443161764166912119278601647584417675198624805792155430066103596346593216406642249425566005295296937844935203372870019028956194354722462402301394076462732150252013793911737923285421362607159388397682619482018574925706408492261583294667835022438301040483942046503942850016010746250356003337835252962819569814786969253671749141667776600249600515230624069162215252042258673965953609280615738419198534660911520443364317294540702272540209608427762306593917781596003874939820490638226591318328691804949402022934809124358223924226247378187999870970015199301707026831149764043122887002343886146404671932237430464203774399030895772459171899383499119070814401932750024859416985933647126007577577668068597663813510677338008862066301)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [769331914254901285074260872714023485516043178197566736,6302382007352917595774227475005983131204985911804137751855,6302292201000083878999724388748967023863267610446177158549,6302292200999905462140459446408998524401415451949092750743,422945496140238414929699846686855465916097247907144808818908513691,51629064364377793236139004008144125202366304744994673584424348,51628377770457621078886189350902094432764801727359004688958883,51628377710591225545887318870495567696811580892292039673038244,769322778442371272233942803508253888164488174403241399,51628377710591225545892763388366302712226404536157393730323960,51628500406018754589039132789709991749312177497305026002863612,51629088884306447090360742394968417419674570650732081993139711]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 62117528743011781385013756661866101075377968881059688072601368334383078279009139564340589396026253852091083575385476391364145079368054528991883689866418415496426033244969814135786401291545878537735262873598228618262134213891109317774882543369957705251867199843634532047355018603219066714424410977319683297869795074486549578743705653152067822124918430093408200557071414565142080600335827568974991518400714626327635172755070888198429273503198283614487586435829542888851991090597696427651300272898916041841589954490549823637135563355883726749564862753913489211433318288419475198379325749468781344533858200962300981379398597038540849009861591381234276568278151840556641788749017990996312349929485286287541829677705177567925850424294234453893568693556470281621411155066632227377233035226924732337990270939983562460708879164466436672295217511646255688898041853612396993533317682593776143887147770194151825762766722565472996962794011571916320560111873562067915973945146692251138614463307145557186500037425275676336781822580261943164612754942162196676589879957579606644020469631999205003471918894811908290178436065464607568373113701055392981562223060169291421352148219946692882429329637141040359348923805179477395863594412690772912560797374596453678521696069409330817726865045006060300448985042116004956799907633515470767903741110859932801670216386886318046556101349446881684098738026709127588579729167691189314729151109270951480035790940056480497481403488052784662730214834904738271068436291829546855065387017053276192360302348685611668518434592786148845793161266156708608396652327737203359072020073412552359355487362263793030429904802029902319632174621751466627702401318076184800262846530141835366830884935399253248304889711324699796297253683306312943369684214427094698840192256115119330023812980610221975916710587450190982863647433661976525211774892638093332676279459308216644276115431363876479576755634722943141433821646670234881997866922797052500463396751909956753958664871763010716771178891401951583229752736626121652982283406628451512947189212197242518587701646127682630367514617953004273643939135575311436998017325263343072581019606232993223632848006473892233992417550916387172775532943237083300941422964371010028474629255846906494223596987883688315113423350159086294068338993555225570331752656131790748408204003871568038417587904183472950961077404179541453307370114480707197954732725554089487256132746152446684845111268707265710547190550777047273194583927338321876951525497433052844706306195796360611761414357091295242517556048433369043793174139027396705433470555532178443373151728596376314127187323258164889365951971250265401601495415819485106804783486229807869351147192425739782026560315463620524324861841068474646304840939645618425074826523350923140102632852801471855596213715614456919863043091501513602745049594768012820588428941522616433777374141911281977948860524859971141517)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [93911471977828524442619971131378648457579122837175]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 184 s27 17920 (Replay.Compact.unpack 184 17920 15434153488772175217611092452128557246062854104465675413419633914812848205465221888959633657971538318366646509137767104697167031241432828536117077901755752670454970850185887843467230646152831163296142908211775116076130825907211362188636501486514783559030001920536405535365344260787119685160431187024932169988601115407462380592291669494404645723384097331822445960795993188379941104441081479824777627805607574197758214528791674601389242342805217246024223489837436275408293311899512122803462688916730513648496381789507254656749890633489061506669953271883804449055117573620684205386853699099723594174027786433609567785839808991638273463901833351808301248205919106109096867627347490364602282090314266615070799306608662737274226731350663371283455565072016024228620904056579401530671971392620537770011745242254115177250092207455723335578592336022442812412779519043090333453881110324625740458426376820570237180752463564075623237749125961000171285922112881418258745843303140016852412128906938778408539764760994840093785467637242537218117161500690)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337520585036877073933455023311775522206556499659123595394678784 := by
  have h := step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))) 18103
  rw [show get s28 18103 = 231584178501592337520585036877073933455023311775522206556499659123595394678784 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have bit10 : assign z 90 = true := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 26 = false := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178501592337520585036877073933455023311775522206556499659123595394678784 : Nat).testBit i → i=29 ∨ i=44 ∨ i=52 ∨ i=65 ∨ i=113 ∨ i=156 ∨ i=168 ∨ i=181 ∨ i=183 ∨ i=192 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337520585036877073933455023311775522206556499659123595394678784 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337520585036877073933455023311775522206556499659123595394678784 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337520585036877073933455023311775522206556499659123595394678784 : Nat).testBit i.val → i.val=29 ∨ i.val=44 ∨ i.val=52 ∨ i.val=65 ∨ i.val=113 ∨ i.val=156 ∨ i.val=168 ∨ i.val=181 ∨ i.val=183 ∨ i.val=192 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
