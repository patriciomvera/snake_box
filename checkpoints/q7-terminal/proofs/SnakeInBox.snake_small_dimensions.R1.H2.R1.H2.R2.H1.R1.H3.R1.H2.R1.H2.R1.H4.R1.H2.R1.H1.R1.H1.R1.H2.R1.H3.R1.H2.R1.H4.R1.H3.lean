import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275109379))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (.fork (leaf 58638879653990817760051331) (leaf 7147429601283)))))) (.fork (.fork (.fork (.fork (leaf 11545476112387) (leaf 37933755179011)) (.fork (leaf 11545744547843) (leaf 37934023614467))) (.fork (.fork (leaf 20342374440963) (leaf 78582687194285503361908741)) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))))) (.fork (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (.fork (leaf 108312969388163) (leaf 1105927)) (.fork (leaf 39033266823171) (.fork (leaf 39033669476355) (leaf 39034206347267)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39035280089091) (leaf 109410601984131)) (.fork (leaf 109411004637315) (leaf 109411541508227))) (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 22541129293829) (.fork (leaf 22541666164741) (leaf 40134925950981))))) (.fork (.fork (.fork (leaf 22541666230281) (leaf 40134926016521)) (.fork (leaf 40134926082057) (leaf 84122371432581))) (.fork (.fork (leaf 110511187435657) (leaf 7379454313395251101828)) (.fork (leaf 7379454317793297612932) (.fork (leaf 41232558546947) (leaf 41232692764675)))))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 41234571812867)) (.fork (leaf 111609893707907) (leaf 111610027925635))) (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149))))) (.fork (.fork (.fork (leaf 24740957921293) (leaf 42333143965709)) (.fork (leaf 24740957888517) (.fork (leaf 42334217674757) (leaf 42334217805837)))) (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 7526974222789667537028) (.fork (leaf 7527046286980775231620) (leaf 1171471)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886)) (.fork (leaf 81605370723245044522893318) (leaf 96217938927759))) (.fork (.fork (leaf 7600842263877932630150) (leaf 82208726765350394861289480)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))))) (.fork (.fork (.fork (leaf 114909770817679) (leaf 114908697043081)) (.fork (leaf 6493974569610265067656) (leaf 7674638256168252850316))) (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 12645793161219) (.fork (leaf 14844816416771) (leaf 14844950634499)))))) (.fork (.fork (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 116008477155459) (leaf 85222285795459))) (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 29138736029715) (.fork (leaf 29139004465171) (leaf 46731190509587))))) (.fork (.fork (.fork (leaf 46732801122323) (leaf 15944596496389)) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (.fork (leaf 29138736029701) (leaf 46732801155093)) (.fork (leaf 29139004465157) (.fork (leaf 46732801187861) (leaf 46732801122309)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 117108257235091) (leaf 117108257235077)) (.fork (leaf 6641530511650192507012) (leaf 7822230220957683957892))) (.fork (.fork (leaf 1237015) (leaf 30238247673875)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 47832447000599))))) (.fork (.fork (.fork (leaf 30238650327059) (leaf 47832447049751)) (.fork (leaf 84023517438318590189256710) (leaf 87421443301523))) (.fork (.fork (leaf 118207768879251) (leaf 118208171548823)) (.fork (leaf 7896026202252887867526) (.fork (leaf 7896026205551422750854) (leaf 1253401)))))) (.fork (.fork (.fork (.fork (leaf 18143619768329) (leaf 84626873552489231146975240)) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760))) (.fork (.fork (leaf 84628054252200188107194376) (leaf 101715094462601)) (.fork (leaf 119309428007063) (.fork (leaf 119309428007061) (leaf 6789122479188201341064))))) (.fork (.fork (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596)) (.fork (leaf 7969822186296669536392) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)))) (.fork (.fork (leaf 1269787) (leaf 17044376608787)) (.fork (leaf 32437673631771) (.fork (leaf 50029859676187) (leaf 32437539397651)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 50031738724379) (leaf 85232590957989897410068490)) (.fork (leaf 102815008776339) (leaf 120407194820755))) (.fork (.fork (leaf 120409073901723) (leaf 6862900449933387776138)) (.fork (leaf 8043618171440365453450) (.fork (leaf 18143888236565) (leaf 51129237069845))))) (.fork (.fork (.fork (leaf 51131384569883) (leaf 51129237020685)) (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084))) (.fork (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 1302559) (leaf 18144022454295)))))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 34636831121431)) (.fork (leaf 34636696870935) (leaf 52228882915351))) (.fork (.fork (leaf 52231030431767) (leaf 86441664369572614550798358)) (.fork (leaf 86441664369572614550798350) (.fork (leaf 86441664369572614550765582) (leaf 122606352326799))))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 122606218043535)) (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054))) (.fork (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)) (.fork (leaf 8191210140627843072142) (.fork (leaf 8191210140077751713934) (leaf 1318945)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 18144022470681) (leaf 53328528793629)) (.fork (leaf 53328528793625) (leaf 18143888220177))) (.fork (.fork (leaf 53328528777241) (leaf 53328528777233)) (.fork (leaf 53328528744465) (.fork (leaf 88521357598865) (leaf 106113677910169))))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 106113677861009)) (.fork (leaf 1335331) (leaf 21442960056323))) (.fork (.fork (leaf 23641983311875) (leaf 23642117529603)) (.fork (leaf 87650737709102135901454371) (.fork (leaf 91820295217283) (leaf 94019452690563)))))) (.fork (.fork (.fork (.fork (leaf 98417499201667) (leaf 124805778268291)) (.fork (leaf 8338730055520019054755) (leaf 1351717))) (.fork (.fork (leaf 29139809902627) (leaf 29140078338083)) (.fork (leaf 55528357404707) (.fork (leaf 55528894275619) (leaf 29140078370853))))) (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 29140078338053)))) (.fork (.fork (leaf 55528894341157) (leaf 55528894275589)) (.fork (leaf 125905692565667) (.fork (leaf 125905692565637) (leaf 6641602578041397330052)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8412526040113757855906) (leaf 8412526037914533249156)) (.fork (leaf 8412526040113757855876) (leaf 1368103))) (.fork (.fork (leaf 30239321546787) (leaf 56627600613411)) (.fork (leaf 30239724216359) (.fork (leaf 56628540153895) (leaf 30239724199971))))) (.fork (.fork (.fork (leaf 56628540137507) (leaf 56628540203047)) (.fork (leaf 127005338427555) (leaf 8486322021408760414342))) (.fork (.fork (leaf 26940786663461) (leaf 57727112241189)) (.fork (leaf 57727649128485) (.fork (leaf 57727649128457) (leaf 89462576903014139050622984)))))) (.fork (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347826474012186542088)) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (.fork (leaf 1400875) (leaf 25841543503907)) (.fork (leaf 32438747504683) (.fork (leaf 58827026571307) (leaf 32438613270563))))) (.fork (.fork (.fork (leaf 58826892337187) (leaf 58827831877675)) (.fork (leaf 32438747488291) (.fork (leaf 58827831894059) (leaf 90068884478223274941366282)))) (.fork (.fork (leaf 90068884532267569981440010) (leaf 102816082665643)) (.fork (leaf 129204361732267) (.fork (leaf 102816082649251) (leaf 129204361715875)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 129205167055019) (leaf 6862972516324592599178)) (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042))) (.fork (.fork (leaf 1417261) (leaf 59926672416781)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307602444))))) (.fork (.fork (.fork (leaf 103915460059301) (leaf 130304812884139)) (.fork (leaf 130304812916909) (leaf 130304812884109))) (.fork (.fork (leaf 8707655931444491223180) (leaf 1433647)) (.fork (leaf 25841409253391) (.fork (leaf 61026049810471) (leaf 61027123585067)))))) (.fork (.fork (.fork (.fork (leaf 61026049810447) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (leaf 131404458745999))) (.fork (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)) (.fork (leaf 8781442908838841073806) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))))) (.fork (.fork (.fork (leaf 1450033) (leaf 26941189365801)) (.fork (leaf 62125695688749) (.fork (leaf 26941189333009) (leaf 62125695688745)))) (.fork (.fork (leaf 62125695688721) (leaf 26941055115281)) (.fork (leaf 62125695672361) (.fork (leaf 62125695672337) (leaf 62125695639569)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (leaf 106114751783057))) (.fork (.fork (leaf 132504104607919) (leaf 132503030849681)) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297))))) (.fork (.fork (.fork (leaf 132504104607889) (leaf 63225610018867)) (.fork (leaf 63225878454323) (leaf 63225475784739))) (.fork (.fork (leaf 63225475784723) (leaf 63225878470707)) (.fork (leaf 63225610002467) (.fork (leaf 63225878437923) (leaf 63225878437907)))))) (.fork (.fork (.fork (.fork (leaf 133603213598883) (leaf 133603213598867)) (.fork (leaf 31339638579221) (leaf 93089501971846011145191444))) (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676))))) (.fork (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))) (.fork (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)) (.fork (leaf 1515577) (.fork (leaf 31339772813353) (leaf 31339772813337)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66524279136309) (leaf 31339772715033)) (.fork (leaf 66524279136297) (leaf 66524279136281))) (.fork (.fork (leaf 31339638497305) (leaf 66524279119913)) (.fork (leaf 66524279119897) (.fork (leaf 136902151184537) (leaf 9150418326558640242840))))) (.fork (.fork (.fork (leaf 1531963) (leaf 94902964506261946789871642)) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754))) (.fork (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562)) (.fork (leaf 94905178124557991190806554) (.fork (leaf 103916399583387) (leaf 9224227823600260169882)))))) (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 33539064504365)) (.fork (leaf 33539064504349) (leaf 68723570860085))) (.fork (.fork (leaf 33539064438813) (leaf 68723570860077)) (.fork (leaf 68723570860061) (.fork (leaf 33538661785629) (leaf 68723570810925))))) (.fork (.fork (.fork (leaf 68723570810909) (leaf 68723570745373)) (.fork (leaf 106115557187757) (.fork (leaf 139101174472891) (leaf 139101174472877)))) (.fork (.fork (leaf 9298010295745849426076) (leaf 1564735)) (.fork (leaf 34638576148527) (.fork (leaf 34638576148511) (leaf 69823216705591)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 34638576082975) (leaf 69823216705583)) (.fork (leaf 69823216705567) (leaf 34638307647519))) (.fork (.fork (leaf 69823216672815) (leaf 69823216672799)) (.fork (leaf 69823216607263) (.fork (leaf 96111964126363120197550110) (leaf 106115691405487))))) (.fork (.fork (.fork (leaf 106115691405471) (leaf 140200686117051)) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (.fork (leaf 140200686117023) (leaf 105015911243935)) (.fork (leaf 140200551866527) (.fork (leaf 140200551768223) (leaf 9371806279240076607646)))))) (.fork (.fork (.fork (.fork (leaf 1581121) (leaf 106115691421881)) (.fork (leaf 106115691421873) (leaf 106115691421857))) (.fork (.fork (leaf 106115557171377) (leaf 106115557171361)) (.fork (leaf 106115557105825) (.fork (leaf 9445602264933327044768) (leaf 1613893))))) (.fork (.fork (.fork (leaf 42336097181701) (leaf 55531042054213)) (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 55531042021381)))) (.fork (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380)) (.fork (leaf 117111747322053) (.fork (leaf 125908377215173) (leaf 125908377247941)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (leaf 8412670170696942895236))) (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 4899528711) (.fork (leaf 5839052807) (leaf 6912794631))))) (.fork (.fork (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)) (.fork (leaf 14430052551) (leaf 15503794375))) (.fork (.fork (leaf 13490512007) (leaf 14430101703)) (.fork (leaf 15503843527) (.fork (leaf 15503909063) (leaf 14430036103)))))) (.fork (.fork (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 1646665) (leaf 48933166964805))) (.fork (.fork (leaf 40136939708425) (leaf 57729796874311)) (.fork (leaf 57730333745223) (.fork (leaf 57729259986953) (leaf 99135754527527676485861384))))) (.fork (.fork (.fork (leaf 114912455614661) (leaf 119310502125765)) (.fork (leaf 128106595147973) (.fork (leaf 110514274869385) (leaf 119311039013063)))) (.fork (.fork (leaf 128107132035271) (leaf 114912455614601)) (.fork (leaf 128107668906183) (.fork (leaf 119310502125705) (leaf 128106595147913)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 817072465783336024931681452042) (leaf 13893214411))) (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (.fork (leaf 14698537163) (leaf 15772278987))))) (.fork (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))) (.fork (.fork (leaf 1679437) (leaf 42336231399437)) (.fork (leaf 59929625469003) (.fork (leaf 59928551710733) (leaf 114912724082885)))))) (.fork (.fork (.fork (.fork (leaf 121510062301387) (leaf 130306155323595)) (.fork (leaf 114912724082829) (leaf 121509793849541))) (.fork (.fork (leaf 121509793849485) (leaf 130305886871693)) (.fork (leaf 8707854109071898083468) (.fork (leaf 44535523139655) (leaf 52232104534087))))) (.fork (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 114912858300615) (leaf 122609439695047))) (.fork (.fork (leaf 131405532717255) (leaf 113813078204559)) (.fork (leaf 1712209) (.fork (leaf 62128917192781) (leaf 62128917192777)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53331750363153) (leaf 62128917192721)) (.fork (leaf 101553901283135817486237712) (leaf 132505178579145))) (.fork (.fork (leaf 132505178579089) (leaf 132505178546321)) (.fork (leaf 8855446076609906966728) (.fork (leaf 8265082710607389065360) (leaf 1728595))))) (.fork (.fork (.fork (leaf 63227757764691) (leaf 63228026200147)) (.fork (leaf 63227623530515) (leaf 102157552558725185994768402))) (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (.fork (leaf 1744981) (leaf 102762089264516544363790356)))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974726246480931749908)) (.fork (leaf 102762974726248130400518164) (leaf 9003002018649834406084))) (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348))))) (.fork (.fork (.fork (leaf 1761367) (leaf 48934106587207)) (.fork (leaf 52232775721031) (.fork (leaf 48934106488855) (leaf 52232641372183)))) (.fork (.fork (leaf 65426780905495) (leaf 103367511432038939215151126)) (.fork (leaf 119311441748167) (.fork (leaf 122610110881991) (leaf 135804250415303)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 119311441649815) (leaf 122609976533143)) (.fork (leaf 135804116066455) (leaf 9076798002144061571222))) (.fork (.fork (leaf 1777753) (leaf 53332287348821)) (.fork (leaf 66526426882133) (.fork (leaf 66526963769431) (leaf 53332287348761))))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 53332287332425)) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369)))))) (.fork (.fork (.fork (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)) (.fork (leaf 103972048106303450790821912) (leaf 136903762043093))) (.fork (.fork (leaf 136903762043033) (leaf 136903762026697)) (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 8265118743802991411352))))) (.fork (.fork (.fork (leaf 1794139) (leaf 52233044189259)) (.fork (leaf 51133398212635) (.fork (leaf 52232909840411) (leaf 50033349713947)))) (.fork (.fork (leaf 104576584825608357357961242) (leaf 122610379350219)) (.fork (leaf 138003542139083) (.fork (leaf 121510733373595) (leaf 122610245001371)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 68725987057755) (leaf 53332555816989))) (.fork (.fork (leaf 51133398294557) (leaf 68725718605853)) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837))))) (.fork (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (leaf 51132995575837))) (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 139103053766869) (.fork (leaf 139103053717709) (leaf 8265136760400524181660)))))) (.fork (.fork (.fork (.fork (leaf 9298167940976811344028) (leaf 9298167940976811278492)) (.fork (leaf 9298167940976408625308) (leaf 1826911))) (.fork (.fork (leaf 69825498701915) (leaf 69825498701911)) (.fork (leaf 53332690001951) (.fork (leaf 69825498701855) (leaf 69825364451359))))) (.fork (.fork (.fork (leaf 69825364418591) (leaf 105784551419033653416149022)) (.fork (leaf 140202699612375) (.fork (leaf 140202699612319) (leaf 140202699579551)))) (.fork (.fork (leaf 9371954918371161194702) (leaf 53332690051161)) (.fork (leaf 70925010329693) (.fork (leaf 53332690018385) (leaf 70925010329689)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70925010329681) (leaf 53332555800657)) (.fork (leaf 70925010313305) (leaf 70925010280529))) (.fork (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))))) (.fork (.fork (.fork (leaf 63228831637603) (leaf 63229100073059)) (.fork (leaf 63228697403427) (leaf 106993846205060452603936802))) (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (.fork (leaf 133606166782115) (leaf 8634112179769926238370)))))) (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 59930430971973)) (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756))) (.fork (.fork (leaf 107598678058756990325784612) (leaf 107598678076773038304034852)) (.fork (leaf 9003074085041039229124) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236))))) (.fork (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (leaf 1892455))) (.fork (.fork (leaf 57731273482311) (leaf 61029942616135)) (.fork (leaf 57731273252903) (.fork (leaf 56631493189671) (leaf 61029808136231)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 108203214782563847118798886) (leaf 128108608643271)) (.fork (leaf 131407277777095) (leaf 128108608413863))) (.fork (.fork (leaf 131407143297191) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (.fork (leaf 66527500755045) (leaf 57731273498665))))) (.fork (.fork (.fork (leaf 62129454243881) (leaf 66527500754985)) (.fork (leaf 62129454227497) (leaf 66527500738633))) (.fork (.fork (leaf 66527500738601) (leaf 57731139051561)) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 66527500509225)))))) (.fork (.fork (.fork (.fork (leaf 108807751488355205487820872) (leaf 132506789404901)) (.fork (leaf 136904835916005) (leaf 136905372803303))) (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 136904835899593) (.fork (leaf 136905372803273) (leaf 8855486620552901755048))))) (.fork (.fork (.fork (leaf 61030211084363) (leaf 59930564976683)) (.fork (leaf 61030076604459) (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)))) (.fork (.fork (leaf 130307900137643) (leaf 131407411765419)) (.fork (leaf 9224444023324234498218) (.fork (leaf 1941613) (leaf 68727060930667)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129722712109) (leaf 68726792478821)) (.fork (leaf 59930565189677) (leaf 68726792478765))) (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605))))) (.fork (.fork (.fork (leaf 62129722466349) (leaf 68726792429645)) (.fork (leaf 68726792429613) (leaf 59930162339885))) (.fork (.fork (leaf 68726792233005) (leaf 110016382146554406048989228)) (.fork (leaf 132507057873125) (.fork (leaf 139104396091627) (leaf 132507057873069)))))) (.fork (.fork (.fork (.fork (leaf 130307900350637) (leaf 139104396091621)) (.fork (leaf 132507057823949) (leaf 132507057823917))) (.fork (.fork (leaf 139104396091597) (leaf 139104396091565)) (.fork (leaf 132507057627309) (.fork (leaf 130307497500845) (leaf 9298240007368016167116))))) (.fork (.fork (.fork (leaf 9298240007368016167084) (leaf 9298226494919463764140)) (.fork (leaf 9298240007367613317292) (leaf 1957999))) (.fork (.fork (leaf 69826572574827) (leaf 69826572574823)) (.fork (leaf 69826572574767) (.fork (leaf 69826438324271) (leaf 69826438291503)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 110620845065368920025317422) (leaf 140203907735787)) (.fork (leaf 132507192090799) (leaf 140203907735783))) (.fork (.fork (leaf 132507192058031) (leaf 140203907735727)) (.fork (leaf 140203773485231) (.fork (leaf 9372026984762366017742) (leaf 9372022478413690945710))))) (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 70926084202605) (leaf 70926084202577))) (.fork (.fork (leaf 70926084202545) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))))) (.fork (.fork (.fork (.fork (leaf 132507192107217) (leaf 132507192074449)) (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896))) (.fork (.fork (leaf 8892402629997261095088) (leaf 9445818464107209818288)) (.fork (leaf 9445818464106941382832) (.fork (leaf 9445818463007429755056) (leaf 114))))) (.fork (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (.fork (leaf 7852679267) (leaf 7852679251)))) (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (.fork (leaf 7986896979) (leaf 7986896947)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 8255332403) (leaf 7718330451))) (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 916112505662633731795905560626) (.fork (leaf 16577896691) (leaf 16846332147))))) (.fork (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16846348531) (leaf 16577880291))) (.fork (.fork (leaf 16577880275) (leaf 16846315747)) (.fork (leaf 16846315731) (.fork (leaf 16309313747) (leaf 16309182643)))))) (.fork (.fork (.fork (.fork (leaf 75566940623010503428030642) (leaf 2007157)) (.fork (leaf 68727597867123) (leaf 66528306159717))) (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727329415269) (.fork (leaf 68727329415253) (leaf 68727329415221))))) (.fork (.fork (.fork (leaf 64329148571733) (leaf 64329148571701)) (.fork (leaf 64329148440629) (leaf 139104933028083))) (.fork (.fork (leaf 136905641320677) (leaf 136905641320661)) (.fork (leaf 139104664576229) (.fork (leaf 139104664576213) (leaf 134706483732693)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 69827109511283)) (.fork (leaf 66528440377447) (leaf 66528440377431))) (.fork (.fork (leaf 66528440377399) (leaf 69826975260775)) (.fork (leaf 69826975260759) (.fork (leaf 69826975260727) (leaf 65428660215863))))) (.fork (.fork (.fork (leaf 65428660084791) (leaf 140204444672243)) (.fork (leaf 136905775538407) (leaf 136905775538391))) (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 2039929) (.fork (leaf 70926621024345) (leaf 113643749955258445950943320)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))) (.fork (.fork (leaf 113643749955257345633878072) (leaf 136905775456441)) (.fork (leaf 136905775325369) (.fork (leaf 136905641238745) (leaf 136904835801273))))) (.fork (.fork (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888)) (.fork (leaf 9445854497302812229816) (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)))) (.fork (.fork (leaf 9445854496202495295672) (leaf 2056315)) (.fork (leaf 69827377979507) (.fork (leaf 68727732068459) (leaf 68727732068443)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727732068411) (leaf 69827243696235)) (.fork (leaf 69827243696219) (leaf 69827243696187))) (.fork (.fork (leaf 67627683504187) (leaf 67627683373115)) (.fork (leaf 140204713140467) (.fork (leaf 139105067229419) (leaf 139105067229403))))) (.fork (.fork (.fork (leaf 139105067229371) (leaf 140204578857195)) (.fork (leaf 140204578857179) (leaf 140204578857147))) (.fork (.fork (leaf 138005018665147) (leaf 138005018534075)) (.fork (leaf 2072701) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)))))) (.fork (.fork (.fork (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)) (.fork (leaf 114852675792886373586534460) (leaf 139105067049149))) (.fork (.fork (leaf 9445872513900345131228) (leaf 2089087)) (.fork (leaf 115457138711704186634747998) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894))))) (.fork (.fork (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)) (.fork (leaf 115457101795695841518534718) (.fork (leaf 140203773386943) (leaf 9445881521099734106334)))) (.fork (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230)) (.fork (leaf 9445881521099197104318) (.fork (leaf 9445881518900173848766) (leaf 70927023841401)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70927023841393) (leaf 70927023841377)) (.fork (leaf 70927023808625) (leaf 70927023808609))) (.fork (.fork (leaf 70927023743073) (leaf 70926889590897)) (.fork (leaf 70926889590881) (.fork (leaf 70926889525345) (leaf 70926621089889))))) (.fork (.fork (.fork (leaf 116061638501487749844697152) (leaf 3162371)) (.fork (leaf 3187075) (leaf 3195139))) (.fork (.fork (leaf 3219847) (leaf 3227907)) (.fork (leaf 3252619) (.fork (leaf 3260675) (leaf 3285391)))))) (.fork (.fork (.fork (.fork (leaf 3293443) (leaf 3326211)) (.fork (leaf 3350935) (leaf 3416479))) (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3490053) (.fork (leaf 3514795) (leaf 3547567))))) (.fork (.fork (.fork (leaf 3383707) (leaf 3211535)) (.fork (leaf 3244303) (.fork (leaf 3326223) (leaf 3375377)))) (.fork (.fork (leaf 3408145) (leaf 3440913)) (.fork (leaf 3457297) (.fork (leaf 3490065) (leaf 3211543)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3227927) (leaf 3277079)) (.fork (leaf 3326231) (leaf 3375385))) (.fork (.fork (leaf 3408153) (leaf 3424537)) (.fork (leaf 3490073) (.fork (leaf 3244315) (leaf 3277083))))) (.fork (.fork (.fork (leaf 3326235) (leaf 3375389)) (.fork (leaf 3391773) (leaf 3440925))) (.fork (.fork (leaf 3473693) (leaf 3490077)) (.fork (leaf 3522845) (.fork (leaf 3359007) (leaf 3408159)))))) (.fork (.fork (.fork (.fork (leaf 3440927) (leaf 3490079)) (.fork (leaf 3522847) (leaf 3359011))) (.fork (.fork (leaf 3457315) (leaf 3375401)) (.fork (leaf 3408169) (.fork (leaf 3457321) (leaf 3195179))))) (.fork (.fork (.fork (leaf 3244331) (leaf 3326251)) (.fork (leaf 3375405) (leaf 3391789))) (.fork (.fork (leaf 3440941) (leaf 3457325)) (.fork (leaf 3506477) (.fork (leaf 3522861) (leaf 3408175)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3457327) (leaf 3375413)) (.fork (leaf 3391797) (leaf 3424565))) (.fork (.fork (leaf 3473717) (leaf 3506485)) (.fork (leaf 3522869) (.fork (leaf 3359031) (leaf 3408183))))) (.fork (.fork (.fork (leaf 3424567) (leaf 3473719)) (.fork (leaf 3506487) (leaf 3522871))) (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3440955) (.fork (leaf 3473723) (leaf 3506491)))))) (.fork (.fork (.fork (.fork (leaf 3522875) (leaf 3244351)) (.fork (leaf 3350935) (leaf 3547567))) (.fork (.fork (leaf 3178821) (leaf 3195205)) (.fork (leaf 3227973) (.fork (leaf 3342661) (leaf 3162439))))) (.fork (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3260743) (.fork (leaf 3293511) (leaf 3342663)))) (.fork (.fork (leaf 3490121) (leaf 3162443)) (.fork (leaf 3195211) (.fork (leaf 3244363) (leaf 3260747)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3342667) (leaf 3178833)) (.fork (leaf 3211601) (leaf 3195219))) (.fork (.fork (leaf 3277139) (leaf 3391829)) (.fork (leaf 3424597) (.fork (leaf 3490133) (leaf 3539285))))) (.fork (.fork (.fork (leaf 3359063) (leaf 3178841)) (.fork (leaf 3277145) (leaf 3359067))) (.fork (.fork (leaf 3391835) (leaf 3539291)) (.fork (leaf 3211615) (.fork (leaf 3244383) (leaf 3277151)))))) (.fork (.fork (.fork (.fork (leaf 3318163) (leaf 3375457)) (.fork (leaf 3408225) (leaf 3440993))) (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3195235) (.fork (leaf 3391845) (leaf 3424613))))) (.fork (.fork (.fork (leaf 3457381) (leaf 3539301)) (.fork (leaf 3457383) (.fork (leaf 3309929) (leaf 3539307)))) (.fork (.fork (leaf 3342701) (leaf 3211631)) (.fork (leaf 3244399) (.fork (leaf 3260783) (leaf 3285391)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3309935) (leaf 3375473)) (.fork (leaf 3408241) (leaf 3457393))) (.fork (.fork (leaf 3482023) (leaf 3506545)) (.fork (leaf 3359091) (.fork (leaf 3539315) (leaf 3252619))))) (.fork (.fork (.fork (leaf 3375481) (leaf 3408249)) (.fork (leaf 3424633) (leaf 3449251))) (.fork (.fork (leaf 3473785) (leaf 3539321)) (.fork (leaf 3187075) (.fork (leaf 3219847) (leaf 3375485)))))) (.fork (.fork (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (leaf 3473789))) (.fork (.fork (leaf 3506557) (leaf 3539325)) (.fork (leaf 3359103) (.fork (leaf 3383707) (leaf 3408255))))) (.fork (.fork (.fork (leaf 3441023) (leaf 3473791)) (.fork (leaf 3506559) (.fork (leaf 3539327) (leaf 3244417)))) (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 1105931) (.fork (leaf 1138823) (leaf 9664782352)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 10200743943) (leaf 10201653272)) (.fork (leaf 10603446279) (leaf 10604306462))) (.fork (.fork (leaf 11543085063) (leaf 11543830572)) (.fork (leaf 11677319175) (.fork (leaf 11678048302) (leaf 12214255623))))) (.fork (.fork (.fork (leaf 12214919222) (leaf 12482723847)) (.fork (leaf 12483354682) (leaf 647175))) (.fork (.fork (leaf 1105999) (leaf 14228185172)) (.fork (leaf 15033171975) (.fork (leaf 15033491552) (leaf 15301640199)))))) (.fork (.fork (.fork (.fork (leaf 15301927012) (leaf 16107044871)) (.fork (leaf 16107233392) (leaf 16643981319))) (.fork (.fork (leaf 16644104312) (leaf 16912449543)) (.fork (leaf 16912539772) (.fork (leaf 9664815120) (leaf 10200743947))))) (.fork (.fork (.fork (leaf 10201686040) (leaf 10604339230)) (.fork (leaf 11543085067) (leaf 11543863340))) (.fork (.fork (leaf 11678081070) (leaf 12214255627)) (.fork (leaf 12214951990) (.fork (leaf 12482723851) (leaf 12483387450)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1695883) (leaf 14227767307)) (.fork (leaf 14228217940) (leaf 15033171979))) (.fork (.fork (leaf 15033524320) (leaf 15301959780)) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 16643981323))))) (.fork (.fork (.fork (leaf 16644137080) (leaf 16912449547)) (.fork (leaf 16912572540) (leaf 83572547584016))) (.fork (.fork (leaf 94567664025616) (leaf 95667175669776)) (.fork (leaf 100065222246416) (.fork (leaf 102264245534736) (leaf 13892714512)))))) (.fork (.fork (.fork (.fork (leaf 116557896908816) (leaf 123154966773776)) (.fork (leaf 125353990062096) (leaf 131951059927056))) (.fork (.fork (leaf 136349106503696) (leaf 138548129792016)) (.fork (leaf 86871619387416) (.fork (leaf 94568200896536) (leaf 95667712540696))))) (.fork (.fork (.fork (leaf 100065759117336) (leaf 102264782405656)) (.fork (leaf 10201194520) (.fork (leaf 13892780056) (leaf 116558433779736)))) (.fork (.fork (leaf 123155503644696) (leaf 125354526933016)) (.fork (leaf 131951596797976) (.fork (leaf 136349643374616) (leaf 138548666662936)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 94568603549726) (leaf 95668115193886)) (.fork (leaf 100066161770526) (leaf 102265185058846))) (.fork (.fork (leaf 10603847710) (leaf 13892829214)) (.fork (leaf 116558836432926) (.fork (leaf 123155906297886) (leaf 125354929586206))))) (.fork (.fork (.fork (leaf 131951999451166) (leaf 136350046027806)) (.fork (leaf 138549069316126) (leaf 95669054717996))) (.fork (.fork (leaf 100067101294636) (leaf 102266124582956)) (.fork (leaf 11543371820) (.fork (leaf 13892943916) (leaf 116559775957036)))))) (.fork (.fork (.fork (.fork (leaf 123156845821996) (leaf 125355869110316)) (.fork (leaf 131952938975276) (leaf 136350985551916))) (.fork (.fork (leaf 138550008840236) (leaf 100067235512366)) (.fork (leaf 102266258800686) (.fork (leaf 11677589550) (leaf 13892960302))))) (.fork (.fork (.fork (leaf 116559910174766) (leaf 123156980039726)) (.fork (leaf 125356003328046) (.fork (leaf 131953073193006) (leaf 136351119769646)))) (.fork (.fork (leaf 138550143057966) (leaf 102266795671606)) (.fork (leaf 12214460470) (.fork (leaf 13893025846) (leaf 116560447045686)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123157516910646) (leaf 125356540198966)) (.fork (leaf 131953610063926) (leaf 136351656640566))) (.fork (.fork (leaf 138550679928886) (leaf 12482895930)) (.fork (leaf 13893058618) (.fork (leaf 116560715481146) (leaf 123157785346106))))) (.fork (.fork (.fork (leaf 125356808634426) (leaf 131953878499386)) (.fork (leaf 136351925076026) (leaf 138550948364346))) (.fork (.fork (leaf 15033172047) (leaf 15034081376)) (.fork (leaf 15301640271) (.fork (leaf 15302516836) (leaf 16107044943)))))) (.fork (.fork (.fork (.fork (leaf 16107823216) (leaf 16643981391)) (.fork (leaf 16912449615) (leaf 16913129596))) (.fork (.fork (leaf 123159530176596) (leaf 125358553464916)) (.fork (leaf 131955623329876) (.fork (leaf 136353669906516) (leaf 138552693194836))))) (.fork (.fork (.fork (leaf 125359358771296) (leaf 131956428636256)) (.fork (leaf 136354475212896) (.fork (leaf 138553498501216) (leaf 131956697071716)))) (.fork (.fork (leaf 136354743648356) (leaf 138553766936676)) (.fork (leaf 136355548954736) (.fork (leaf 138554572243056) (leaf 138555109113976)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 9] (by decide)),(m.upC 1 0 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 5] (by decide)),⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 0 [1, 7, 19] (by decide)),⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [1, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [7, 19, 35] (by decide))⟩,⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),⟨(m.upC 5 0 [7, 1, 13] (by decide)),(m.upC 5 0 [7, 1, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [7, 13, 37] (by decide))⟩,⟨(m.upC 5 0 [1, 13, 21] (by decide)),⟨(m.upC 5 0 [1, 21, 37] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 21, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 7 1 [6, 15, 39] (by decide)),(m.upC 7 1 [5, 3, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.upC 8 0 [9, 10, 0] (by decide)),⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩,⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 25] (by decide)),⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [13, 1, 25] (by decide)),⟨(m.upC 9 0 [13, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩⟩,⟨⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 0 [11, 14, 26] (by decide)),⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [8, 14, 26] (by decide)),(m.upC 10 0 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)),⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 11 0 [10, 15, 3] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 3, 27] (by decide))⟩,⟨(m.upC 11 1 [10, 27, 43] (by decide)),⟨(m.upC 11 1 [9, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 8] (by decide))⟩,⟨(m.upC 12 0 [13, 14, 28] (by decide)),⟨(m.upC 12 0 [13, 14, 44] (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))⟩,⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),⟨(m.upC 13 0 [12, 15, 9] (by decide)),(m.upC 13 0 [12, 9, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 13 0 [12, 29, 45] (by decide)),(m.upC 13 0 [9, 5, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 10] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 14 0 [15, 12, 30] (by decide)),(m.upC 14 0 [15, 10, 30] (by decide))⟩,⟨(m.upC 14 0 [12, 10, 30] (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 0 [10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 6, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [12, 6, 46] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [14, 13, 11] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 47] (by decide)),⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 7, 31] (by decide)),(m.upC 15 1 [11, 7, 31] (by decide))⟩,⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 16 1 [18, 24, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 19, 25] (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 0 [16, 21, 49] (by decide)),⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [19, 21, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [19, 21, 1] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 25, 1] (by decide)),⟨(m.upC 17 0 [19, 25, 49] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 49] (by decide)),⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)),(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩,⟨⟨(m.upC 18 0 [19, 16, 26] (by decide)),(m.upC 18 0 [19, 16, 50] (by decide))⟩,⟨(m.upC 18 0 [19, 22, 26] (by decide)),⟨(m.upC 18 0 [19, 26, 50] (by decide)),(m.upC 18 0 [16, 22, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 0 [16, 26, 50] (by decide)),(m.upC 18 0 [22, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 50] (by decide)),(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩⟩,⟨⟨(m.upC 19 0 [18, 17, 23] (by decide)),(m.upC 19 0 [18, 17, 51] (by decide))⟩,⟨(m.upC 19 0 [17, 23, 51] (by decide)),⟨(m.upC 19 0 [23, 3, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 0 [21, 22, 28] (by decide)),⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 16, 52] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩,⟨(m.upC 20 0 [22, 16, 28] (by decide)),⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩,⟨⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 52] (by decide)),⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩,⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩,⟨⟨(m.sepC 21 (by decide)),(m.upC 21 0 [23, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [20, 29, 53] (by decide))⟩,⟨(m.upC 21 1 [23, 29, 53] (by decide)),(m.upC 21 1 [29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.upC 22 0 [20, 18, 6] (by decide)),⟨(m.upC 22 0 [20, 18, 54] (by decide)),(m.upC 22 0 [20, 30, 54] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 22 0 [20, 6, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.upC 22 1 [30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 55] (by decide)),⟨(m.upC 23 0 [22, 19, 7] (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 55] (by decide)),⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 0 [19, 7, 55] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 23 1 [22, 21, 31] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 31, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 31, 7] (by decide)),⟨(m.upC 23 1 [21, 31, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [31, 7, 55] (by decide)),(m.upC 24 0 [25, 26, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 16, 56] (by decide)),⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩,⟨(m.upC 25 0 [24, 27, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))⟩,⟨(m.sepC 27 (by decide)),⟨(m.upC 27 0 [26, 25, 19] (by decide)),(m.upC 27 0 [26, 25, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 27 0 [26, 25, 59] (by decide)),(m.upC 27 0 [26, 19, 11] (by decide))⟩,⟨(m.upC 27 0 [26, 19, 59] (by decide)),(m.upC 27 0 [26, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 19, 11] (by decide)),(m.upC 27 0 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 0 [25, 11, 59] (by decide)),⟨(m.upC 27 1 [31, 11, 59] (by decide)),(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 25, 21] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 13] (by decide)),(m.upC 29 0 [28, 25, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 13, 61] (by decide)),⟨(m.upC 29 0 [25, 21, 13] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [25, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩,⟨(m.upC 29 1 [28, 31, 21] (by decide)),⟨(m.upC 29 1 [28, 31, 61] (by decide)),(m.upC 29 1 [31, 21, 61] (by decide))⟩⟩⟩,⟨⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [28, 26, 22] (by decide)),⟨(m.upC 30 0 [28, 26, 14] (by decide)),(m.upC 30 0 [28, 26, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [26, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [26, 22, 62] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [22, 14, 62] (by decide)),⟨(m.lowC 30 0 [31, 28, 26, 22, 14] (by decide)),(m.upC 30 1 [31, 28, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [31, 28, 14] (by decide)),(m.upC 30 1 [31, 28, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 22, 14] (by decide)),(m.upC 30 1 [31, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 14, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 14, 62] (by decide)),⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 31 (by decide)),(m.upC 31 1 [30, 29, 27] (by decide))⟩,⟨(m.upC 31 1 [30, 29, 23] (by decide)),(m.upC 31 1 [30, 29, 15] (by decide))⟩⟩,⟨⟨(m.upC 31 1 [29, 27, 23] (by decide)),(m.upC 31 1 [29, 27, 15] (by decide))⟩,⟨(m.upC 31 1 [29, 23, 15] (by decide)),⟨(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 0 [35, 37, 1] (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),⟨(m.upC 33 0 [37, 41, 1] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 41] (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))⟩⟩,⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [35, 2] (by decide)),⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩,⟨(m.upC 34 1 [38, 50] (by decide)),⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 3] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),⟨(m.upC 36 1 [38, 44] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 53] (by decide)),⟨(m.upC 37 0 [36, 53, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩,⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩,⟨(m.sepC 39 (by decide)),⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 39 0 [35, 47, 7] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.sepC 40 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),⟨(m.sepC 41 (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 40, 34] (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 0 [34, 58, 10] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.upC 42 1 [43, 40, 34] (by decide)),⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 0 [42, 41, 59] (by decide)),⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 47, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 59] (by decide)),⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 0 [45, 36, 12] (by decide)),⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 0 [40, 36, 12] (by decide))⟩⟩⟩,⟨⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 60] (by decide)),⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 47, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 37] (by decide)),⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 61] (by decide)),⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 14] (by decide)),⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 62] (by decide)),⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩,⟨(m.upC 47 0 [46, 45, 63] (by decide)),⟨(m.upC 47 0 [46, 43, 39] (by decide)),(m.upC 47 0 [46, 43, 63] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 47 0 [46, 39, 63] (by decide)),(m.upC 47 0 [45, 43, 39] (by decide))⟩,⟨(m.upC 47 0 [45, 43, 63] (by decide)),(m.upC 47 0 [43, 39, 63] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 49 (by decide)),(m.upC 49 0 [51, 53, 33] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩,⟨⟨(m.upC 50 0 [51, 48, 34] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [51, 34, 18] (by decide)),⟨(m.upC 50 0 [48, 34, 18] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 49, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [50, 55, 19] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [49, 35, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 19] (by decide)),⟨(m.upC 51 0 [55, 35, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 0 [54, 36, 20] (by decide)),⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 21] (by decide)),⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 49] (by decide)),⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 37, 21] (by decide)),⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 62, 22] (by decide)),⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 62, 22] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩,⟨(m.upC 55 0 [54, 53, 63] (by decide)),(m.upC 55 0 [54, 63, 39] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 55 1 [54, 53, 39] (by decide)),(m.upC 55 1 [54, 51, 39] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩,⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.sepC 59 (by decide)),⟨(m.upC 59 0 [63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [58, 51, 27] (by decide))⟩,⟨(m.upC 59 1 [58, 43, 27] (by decide)),⟨(m.upC 59 1 [57, 51, 43] (by decide)),(m.upC 59 1 [51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩,⟨(m.upC 60 0 [61, 62, 56] (by decide)),⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩,⟨(m.sepC 61 (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [60, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)),⟨(m.upC 62 1 [54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 47] (by decide)),⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 63 0 [61, 59, 55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 1 4 (by decide)),⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 6 (by decide)),(m.bitC 6 1 (by decide))⟩,⟨(m.bitC 6 2 (by decide)),⟨(m.bitC 6 5 (by decide)),(m.bitC 7 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 7 1 (by decide)),(m.bitC 7 2 (by decide))⟩,⟨(m.bitC 7 3 (by decide)),⟨(m.bitC 7 4 (by decide)),(m.bitC 10 1 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.bitC 10 2 (by decide)),(m.bitC 10 3 (by decide))⟩,⟨(m.bitC 10 5 (by decide)),(m.bitC 11 0 (by decide))⟩⟩,⟨⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩,⟨(m.bitC 11 4 (by decide)),⟨(m.bitC 12 2 (by decide)),(m.bitC 12 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 12 5 (by decide)),(m.bitC 13 0 (by decide))⟩,⟨(m.bitC 13 1 (by decide)),(m.bitC 13 2 (by decide))⟩⟩,⟨⟨(m.bitC 13 3 (by decide)),(m.bitC 13 4 (by decide))⟩,⟨(m.bitC 13 5 (by decide)),⟨(m.bitC 14 0 (by decide)),(m.bitC 14 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 14 2 (by decide)),(m.bitC 14 4 (by decide))⟩,⟨(m.bitC 14 5 (by decide)),(m.bitC 16 0 (by decide))⟩⟩,⟨⟨(m.bitC 16 3 (by decide)),(m.bitC 19 0 (by decide))⟩,⟨(m.bitC 19 1 (by decide)),⟨(m.bitC 19 3 (by decide)),(m.bitC 20 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 20 2 (by decide)),(m.bitC 20 5 (by decide))⟩,⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩⟩,⟨⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 21 4 (by decide)),⟨(m.bitC 21 5 (by decide)),(m.bitC 22 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 22 3 (by decide)),(m.bitC 25 0 (by decide))⟩,⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩,⟨⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩,⟨(m.bitC 25 5 (by decide)),⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 26 2 (by decide)),(m.bitC 26 3 (by decide))⟩,⟨(m.bitC 26 4 (by decide)),(m.bitC 26 5 (by decide))⟩⟩,⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩,⟨(m.bitC 28 2 (by decide)),⟨(m.bitC 28 3 (by decide)),(m.bitC 28 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 28 5 (by decide)),(m.bitC 30 2 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 33 0 (by decide)),(m.bitC 33 1 (by decide))⟩,⟨(m.bitC 33 2 (by decide)),⟨(m.bitC 33 5 (by decide)),(m.bitC 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 3 (by decide)),⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 35 4 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 39 0 (by decide))⟩,⟨(m.bitC 39 1 (by decide)),(m.bitC 40 1 (by decide))⟩⟩,⟨⟨(m.bitC 40 3 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 2 (by decide)),⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 42 0 (by decide)),(m.bitC 43 0 (by decide))⟩,⟨(m.bitC 43 3 (by decide)),(m.bitC 44 0 (by decide))⟩⟩,⟨⟨(m.bitC 44 1 (by decide)),(m.bitC 44 5 (by decide))⟩,⟨(m.bitC 46 1 (by decide)),⟨(m.bitC 46 2 (by decide)),(m.bitC 46 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 4 (by decide)),(m.bitC 47 0 (by decide))⟩,⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩⟩,⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 48 1 (by decide)),⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 49 3 (by decide)),(m.bitC 49 5 (by decide))⟩,⟨(m.bitC 50 3 (by decide)),⟨(m.bitC 51 4 (by decide)),(m.bitC 52 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 53 5 (by decide)),(m.bitC 54 1 (by decide))⟩,⟨(m.bitC 54 2 (by decide)),⟨(m.bitC 54 3 (by decide)),(m.conC 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 54 4 (by decide)),(m.bitC 55 0 (by decide))⟩,⟨(m.bitC 55 1 (by decide)),(m.bitC 55 3 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.bitC 55 4 (by decide))⟩,⟨(m.bitC 56 0 (by decide)),⟨(m.bitC 56 5 (by decide)),(m.conC 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩,⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨(m.bitC 59 3 (by decide)),(m.bitC 59 5 (by decide))⟩,⟨(m.conC 0 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩,⟨⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩,⟨(m.bitC 62 4 (by decide)),⟨(m.bitC 62 5 (by decide)),(m.bitC 63 2 (by decide))⟩⟩⟩,⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 1 4 0 (by decide)),⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩,⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩,⟨(m.pairC 2 0 22 0 (by decide)),⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 26 0 (by decide)),(m.pairC 2 0 28 0 (by decide))⟩,⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩,⟨(m.pairC 2 0 47 0 (by decide)),⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩,⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩,⟨(m.pairC 2 1 61 0 (by decide)),⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩,⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 26 0 (by decide))⟩,⟨(m.pairC 4 1 26 0 (by decide)),⟨(m.pairC 4 0 28 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩,⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩,⟨(m.pairC 4 0 55 0 (by decide)),⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩,⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩,⟨(m.pairC 7 0 26 0 (by decide)),⟨(m.pairC 7 0 28 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩,⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩,⟨(m.pairC 11 0 14 0 (by decide)),⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 26 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩,⟨(m.pairC 11 0 38 0 (by decide)),⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩,⟨(m.pairC 11 0 55 0 (by decide)),⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 26 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩,⟨(m.pairC 14 0 41 0 (by decide)),⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩,⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 26 0 (by decide)),(m.pairC 21 0 28 0 (by decide))⟩,⟨(m.pairC 21 0 38 0 (by decide)),⟨(m.pairC 21 0 38 1 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩,⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩,⟨(m.pairC 22 0 28 0 (by decide)),⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩,⟨(m.pairC 22 0 49 0 (by decide)),⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 26 0 28 0 (by decide))⟩,⟨(m.pairC 26 0 38 0 (by decide)),⟨(m.pairC 26 0 38 1 (by decide)),(m.pairC 26 0 41 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 26 0 47 0 (by decide)),(m.pairC 26 0 49 0 (by decide))⟩,⟨(m.pairC 26 0 55 0 (by decide)),(m.pairC 26 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 61 0 (by decide)),(m.pairC 28 0 38 0 (by decide))⟩,⟨(m.pairC 28 0 38 1 (by decide)),⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 55 0 (by decide))⟩,⟨(m.pairC 28 0 59 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩,⟨(m.pairC 38 0 49 0 (by decide)),⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩,⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩,⟨(m.pairC 41 0 55 0 (by decide)),⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩,⟨(m.pairC 47 0 59 0 (by decide)),⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 55 0 59 0 (by decide)),⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100441601,5100507138,9395474435,36243148804,37316890629,39464374278,43759341575,39464439816,43759407113,39464570890,43759538187,43759800332,28589718409230,46181904453647,151735020720144,46182978195473,151736094461970,81369497767955,310099059052564,327691245096981,362875617185814,433244361363479,327692318838808,362878838411289,433247582588954,433251877556251,50583172648990,59379265671199,59379802542112,332092513292321,340888606314530,464033908625443,340889143185444,85771840229413,94567933251622,94568470122535,367281180872744,376077810765865,393669996810282,499223113076779,19596021804,23354118189,27649085486,55572729904,57720213553,62015180850,53959954483,57720410164,62015377461,62015639606,57718050871,62013018168,195732667797562,160547220000827,230919187501116,230921334984765,230917037920318,459649822396479,512426380529729,442056560644162,477244156055619,512428528144452,459649820430405,512430675628102,477242006474823,512426378563656,398961164933269543421546570,55572861003,58794086476,63089053773,55033827406,58794152015,63089119312,63089512529,63086891090,34536232497912903700564,169343313154133,239718501879894,239714204815447,459650896138328,486040249208921,521224621297754,459650894303323,486039175204956,486039173369949,521223545458782,21745864800,25503961186,29798928484,21206896742,56109797480,59867893866,64162861164,55570829422,408630210234900743977504879,195736426352752,208931102888049,195736424386674,208930563919987,261707122053236,477245766996085,490440443531382,543217001664631,477245765030008,490439904563321,543216462696570,208932176760955,204533591281788,208931637792893,200133397287038,490441517404287,552014168559744,486042931925121,490440978436226,427975384820241810414702723,34536448719079703908484,230925093933189,244119770468486,230925091967111,226525971714184,244119231500425,512434434576522,525629111111819,512434432610444,525628572143757,244120844341390,239722258862223,244120305373328,525630184984721,521231599505554,525629646016659,31947657364,33021399189,31410196630,31409672343,31408623768,33021464729,31947067546,31946543259,31945494684,33020809373,33020285086,33019236511,26577834144,26576785569,22281818274,3664450022650534889795930886307,66311590052,67385331877,65774129318,65773605031,66311000233,66310475946,67384742059,67384217772,60941766829,56645750958,302267762492004626020765871,274910391472304,266113224183985,266113223659698,266113222611123,274909317206196,274909316681909,274909315633334,257312835670199,257312834621624,257308539654329,556419732115642,547622564827323,547622564303036,556418657849533,556418657325246,538822176313535,279308438048960,266113761120449,266113760596162,266113759547587,279307900653764,279307900129477,279307899080902,261711418069191,261707123101896,560817778692297,547623101763786,547623101239499,560817241297100,560817240772813,279309511921870,274910928015567,274910927491280,274910926442705,279308974526674,279308974002387,279308972953812,270508584964309,270504289997014,560818852565207,556420268658904,556420268134617,556420267086042,560818315170011,560818314645724,560818313597149,552017925607646,552013630640351,379611858025047785011482849,3723878398533908715133967536355,33945864616760112255206,374793864665728548109258986,27451673835331179581677,3367337155829698736959615799534,1851340786573205404646491160354512563736815,311907879299243541086212337,23909610725211147210994,2416152820,4026765558,6174249207,10469216504,36780085498,38390698236,40538181886,44833149184,3490025730,4026896644,7248122118,11543089416,37853958410,38390829324,41612054798,45907022096,120960507810065,129756600832274,116561923903763,116561923379476,129757137703189,120959970414870,129756063437079,129756062912792,411265404080409,411265403556122,391704363136410020340699419,391706724319651455163306268,31289353326164871090461,33650536567599693697310,33650680682787769553183,394124871286943072905269536,33945864629959086248225,191337842970914,200133935993123,186939257491748,472847183614245,481643276636454,468448598135079,226526510551336,235322603573545,222127925072170,508035851194667,516831944216876,503637265715501,508035312226606,2357267556681259372349974155567,101210296625,110874169650,37635807919851809476916,379619974628471217820340534,2079965361398734984301899256120,111947714873,110337102138,102820909371,111947911484,102821105981,110876397886,3050432971794649084212494340415,3733767402735228284338795843904,20203726429766389912307142815322438,114094936391,25475964284228668315065503156441418,461828554846805744978694476,473913975381508598435877197,494455678061052546466845007,24339961177120204072243441976840529,3644784427818549221701916823890,22068380863841420033864592079065427,158197117715687752731464747466059223382,2367220645020199975997378335063,2535607095586705494856107430232,2060145022143449308805405741401,113021456730,82956423515,116241895772,696982703006230876627884922821027457634657,3050424500902124420003460845924,301056917940763964056211817,24989077512599129068293972283920746,696978715322273208257674721511243397075309,85080409585215455019622469322819801457,5709682305685905030576451060872606052309700978,291385511383846930658562420,36750364204313750999414,295010370147117758516138360,85080409585223917500413821525277938041,3268312835528038054057002471803,291386101679666085457367421,20203726420095426365493659035701633,126291426936989628764777006963582243204,3050355591687630447788254073223,111410909576,84567363977,116242747787,102286266764,113023685005,102284235150,110874038671,101210362256,309521760167592166357209489,30550979072081988686228,1709784646780773366659653855012440492937622,30551231273664879989145,113021522330,478750269027835068952154523,484784271504135513069195677,3723878398533872666537954611614,102285480352,3070237586602510439716137669025,112486027682,3773396000105323967912179667363,2198811231504886504404969623973,113022505382,37783417958417406103977,3783299521305122794240196153770,2535592580064073812629827588526,2466236504464184582819367489970,170161387127468202615645079795671437750,309520579395827449621615031,470287788290532664729211321,105505984956,470277161668759962972721597,67797605706495997883648211980384342465,84567036355,3119739471842978618173023195588,3070244840157428127491185906117,102283776455,233350873089307347243700681,170161387176959206638004697094633230795,2416744297419774144189433156044,309522645683402684265075149,20771653687573164220604610439745999,3119763660248158960297195803088,309521760167618521347166674,105505788371,3723877189608053071708579172821,309521760077451992008266200,170161387157184808187556202357419348445,102823268830,461828407236833154376339936,3763492480381354750471275680227,10304702164991478401066422056653284,111948763621,301056475002715806500065767,309522645611327497235796457,84411008364206417289128929221346529771,10304702166201142054406405964435951,3050424501049752422387882791408,37783526058004213338610,111412810227,102286004724,37192671763905632932342,20771653671856980991661840149975548,83493163518,111950074367]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 9007681587416612418442572446450980854243377800890759589559406868987553748890980058087722070329262437725682555693527367471329896321313072388312481241420660893469078411221672526929106417629970073048311715779887369772597924475080163519839346752114657186584459770189945248513529575051824656738007897507197552747291159311349328896560559017729139552114875763716625439460205560910549961122393922881462575245791044816832294028270041309683470935589473936809307533950090523618603916322969647710064151948878137570618595530459693018349722547626073289756494661252978541858348439185483132628814705010302941192863780561165083293718653664945637046339626464079615500747737366057641884750833781571145556952264841033693509885679795331753261926424282223928743774808072505619146055358822779047355840387991427213536871348279686389118114004144053704716990065491963765607521895437886640896200161123018082961966822783604941308181309576492634350653602319817838529528147924812945417991085014501296670722751130932396709715621001198003533545835843770984581220408346837581396425418772003552706281573460587140000971791099781659881041829002553377278435344098221463140563154013199525400185174547713609283451790029765427933552036607693663650784545842915144784361120979919697957487287297252121712895657848265448274084887852291688850922648015364674976912153440136200440218164110542697917777223755424958889490397222178714121988850257151283279613819021665056816732463606076939378092414533160549986366053907049797666038910858773245352742690726754820874626034202817652128211659526051061110543752507275672455448739178405559327409534828607123112887712569744919568034570414028145122850629809830987765990855648415942795159384328950287558316623198499157098183881430552870315335435348821385682012816183614691262626793320858703580037524203134648527671803330868273892178462343441713287968846356311626886193936687048067759890325702383327505952019394648794250372640400329005434086848242666299956142684501937724043121996578635901798421597088084601154089697659493745182787698064643430124558293027064640297475539288479250142060460400280691063893504570850397993312777621517462531495246667005144552590192798141960113544854881374313396489996483535728773271291291997109272979180018218569771295028022959276516021280050150196674557791803536852739667105404124909436873535931579988414631507313375485378690867574636924194286605149302930292587900338704524085828571209170173186881856678347575686889756419604315331606998194689399132477965434170343608400503414154917958551101169398554633629463104320788526637425587241910416716480715103557233565536649345130356401780215813946550488891362759716578305199278159592303656620666556055187243557514693545534582118438717759526827161664101381251872259265008865961423073754278580810463106655311282830655766148020160013502300749159778409446010063855919819947552115902839679346028349238105457911942215469951470116563102485144297127727912384791881020763734603075291463177277741416121922412134421576270103978539281260278496328527478666999670225034033837986872119233156555729248710367421990734419359850973731232658984119440005068438452800054457293230874651278162968036095867385611037248023843839122371899673601872606464343614940792370279229456945750912115709290471893493644066571940670692503359251398184025433615662472402618352477573209277759591940987426493400598522597672002707926599148266772346374142646295736678003869321449686601072862497777708036464486950540934266869057775950445615045962878702467284857646828882787962359739094223988051319397192761196225161770643645655763947344774248141755347335056352404761528028726790932328228298067790661682060791695504272900882900798707298118103044951680897446984818412670003739014625320160367999839796730093787341303099707286570139566827343955968680893441535675982550400106929968984036362361770365037473409976389105035391352046700395076052425398402369837404388106727288324779886784033461981244044611841376020060272595510073341810063258170032415474126570513138491962387169497892905105302809373749656421783296734914162821258835224760687234663982769184460220638771694425716371635384696827402959680894949229010779061415148473526992799988372711078781406342358254602613881810222492980150776151675502302179607934983886378568387748926525572250168330787840419210571637414462246238152209603849894076412817411112352956371200238219077615618)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [102284038656,3773381483992414502928971338241,25151356591633120091278263918105092,3783299521305122734857978089989,20771653668229170118764887961440776,284130628156466261864092169,25151445801896717317554086385226252,82956292621,83493556751,9817300338970708342938067867996690,114095002131,102820712981,24015492156778941603716304036172310,102820975128,3080149578991026791500423827993,3723878399419406515654096589338,10385831768338971542009828030419484,1881880445346907620353327534621,101211345439,2466266734841771506305476989473,297430878405763610013012514,3050428136091370625695795515939,3773381483992360453135567819300,2535609513438380695726400180773,24339961177118580650671964993720870,10304078169458791172989369094705703,114094805544,3763492480381408740881655829033,302266581756288516842918442,3050406367162458202950262493740,309522645611314291016176173,555392668548685884668290331002590109766191,33650104160455031427633,29856974740725743986936139547644468,3723878398533908730519077163574,25151356598886822673028006196384311,4159629665732441675994727584312,99062551102,3080135061992547499192058253887,301058836456188620449813057,24989077542822864908519858592584258,70456386216624323759461067773664432710,30506011840789780536712606355067463,23041728506159402222755218484400717,111946928719,372358007887384040822149713,115170382423,461828554846790351815905881,3367340786149004507199608328794,3050356800613450062417428124251,3050356800613450082208637424220,24339961177118580614623374885818974,30992789678531565930422283925426783,3783298311641415349487571767904,30830530399284500837729454481379942,30830520495764186554687255288386151,116242420337,1938453072505124126963317885601132298506867,30506011840789780536677421177148021,479948568225676996370371191,70452816175774495827795735522111001210,24989077512599129068293976579412603,479958604479581744309408381,400169500385016218778800766,70457359891139638563532955323616924289,115168023170,3060294170850303987673679401604,3050424501049680358194627777259,696982703006230821012279327862065770959644,30830520495764186410572067213316904,116242682713,3773381483992342438735716324187,93546096650170213563248991355593886286053739762625,85080734143412216007620653001469498307,3080135061992547499192057729988,3773381483992360453135567295429,24015403004544226530929624579445703,25475914766627096899847914417198024,1938453072505124126963317885607733932200906,30830530399284500837764636974945230,30506011848043778176258149627237327,22716853402797709424417319644861393,22717170333583424789525594194351058,3783299521304960605267365434324,25151445798269497118827035401425878,114097165271,29856974740725743986936139279012825,115168154586,3119720129029576518541408605148,253228318989209752806616308309103350755,83492639716,3723877189608053071699988222949,2773151319101256880726643184614,3723878398533908723922275439592,30830530399284500837703066202313705,25151356598886822673028008880935914,25151356598887265412911171535934443,116242879468,25475914766626949163759140548285421,3109858921414614335080339772398,3109858930269051490465220039664,3070244839271966393151471260660,28558900489821458297999871284515829,3070244839271966393155766752247,459410555597551108461859832,22717170333583424735482398665905145,3763492480676610742045980365818,25232189124438297957444504305406972,3060299007143878265344639767550,111409665023]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 39825852503329051134640592114587401492543188978900220670819985892850762114549236024109525483298063353782557549477984277925392065924739326757126078406875944921510517490905999774048234878386679112398752756604223084873670004231825622444338988764016852829623298742139671897968020186271042029591267936222606419773102591877702816350617151783793844865069552083935235709277627500942851023236680924589926150371964658251273409354274803958636897923774153742233459078844079784787674763366807492079280719111066247500523211573963425359354660096687856977713476685210958476587580877121569397126022237730713882565889676983551782229449034649000192723667812521494661904615999334312150257477282133898393472426963772465275432939883095281699925462132562900804606922777783475372911943124881027784702709892424046673684056519774913974352552853285998197220434419523267090065939437610778594957163040116935971835159852605841905196849747571251842426268845234801008426480057226842921907832338203145598710597117493781950517179801247634033640519935005885787061289830877928123279716736403812868180102347120143588177068374569317194493443729038033730776372217312070663876203757819442089470303009746814222236545171620484219002628860677779477812123260621861057452985177432402024717721612404474701891559060251773075010205772645291982140501958161545923462500348518121383025310705242932282916607211946144305988407447733413561862507620361084379475923080169980239236992501488082712132181156378135522586818180630543750414608657210833302453476534971650428439294360502978847995269290706636434013991887614868209208437704620329145084689140262519720830833196945513290810950281528534493020044799811986545550440778964784235563623572228506000747824862986302424974899559026939405923929573660398731750837042085947642463220603570514075380779050210619653150342485244763259211328772417027970576155848193696602103162572271461797415423904583238197371429887619624021718375865776841474904594341988458180161161425768581372531484509760458748461982979114250103147890994980811119161052172746630770227689240510642597685968436545948957506783217144253166809661449291232388434334545371897441509871544475233707460847203362315277105590594658764864567787538579464251983157684060121751017225009328117804371113756507083255055257812712464758532872294450943502916166752669930017388283006693775701036595224593684298486337274598282525739516316915226268284047850270065491886914218172146051384674355514602847199112718331605893674835086160446165231520949803846644331603736950717183043357172413775193737301293133674398274408641892417271503608610284312437585747086953079866074848112333659967110347372353362116453607541555725607299564245276829899661720123777998112287622799044675824761895267414265721018590036817734570219044917910531659685104570654007140595653795794445268339607426811642685676269831066158943048645186379417373096432027191216885376803368736847142829475127911173054190795675094864609809500270894990574080847905283520399454061637002390495388037313550440796784902828414311540250525852362533185602479427574224674544314047715357153489478470522389597500454243806006411209901266229792593250624667802925807350657896358589820722956232501310831174378186250955936586880321816951556551754079944433887583220796615763024346152730878840931566)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [82955506688,3060284498263155432327999656961,84566512643,3783299521305122734856098255877,3783299521305122776637540635656,3783299521305122741453168022537,102283252746,3773352469772257303686535320587,115169989644,3773381488715303467134850044942,84567299088,379621450313938518376616978,696981374102783336583550534367036677166099,25475914764209097614608468057953303,24015403004544226548948421135438872,23041728506161468258095874416710681,85080734083956028483959120700346536989,77103986340849304360926141043612718112,3367345621852282965716307153953,287752387290192786956194850,28883270503974387380156560709915684,4119990187291991602618944328741,3763492480381408725488492254246,3109780340941191465814249509927,22717170333585490824875045145941032,111947453481,3763492480381408776077034001450,374776154674522877107835948,3070166259093691429063660082221,127895220370994013727906730510039206600894300591153,33650104151658132509747,114094019636,113020539957,110873252918,28558900526089675536221329599468599,249922448552422044946299815446302037051,24015403004543193405155310282773564,3723878399419406482655862363197,29856974723800044570495402229896254,372366714822651027402134591,372367305118461386107786304,4209129124560900398920001328193,3793181271361012626553895588930,5397335743342004957008384139956039195459458115,3070273863969513885511768937540,571731539559820266956078559138598772413509,34831632655246777521223,3050424501049698372594478257226,3070233959382329738058779628620,454574557099129818909021263,3624823851101936661010415195216,3733767407458171298338078069845,189424401348636873194902144500269454430,691534197289090745499707799550777822418020,84413117695186279659306161701256828005,680645824944624516937202231289189549872238,10385851611652834860714722671236213,489630011036498777707058296,9612955464063916838501131592525276676139279777032563299458,3723878399124258614864468776069,3783299521305122770042350179462,70456386216624325530816945786311742602,9317956058027188911068416241286539404453251273538647954574,32470161148251430589584,454574999821002989960434834,379620269776376397172642964,37192743583977506772118,37192743713720954688665,3783299521304906568672933287066,696981374102783361978372380764608531010716,116241962141,114096772255,23909826915584906826913,127895220419994674564521869248765150071068923040930,33649779844097590301860,35420667275173707650214,36601258895891119215784,26861378024972473799850,23909718829193849738412,34684040540910610683054,33059484033738884519088,23041728536384761322409794609124529,4540129834176255155,32321614270791040505013,3763491271455481050852513191095,304684726309254859926181048,224887063754246604966532282,224887063195659512342090939,304676167290359179633464508,3724005336778040008708384887997,303476393019612087007188158,37191554706249824998592,102822352066,3793203037191682791817545258179,270826244341085788651361476,3773395996563116707419159270597,3763492480676610709047746139334,470287197922664710911759560,459410703171527897864082634,10385851581424081578169382155883727,22717170333583424789525594193958096,680637185043761743939122031412482794525905,30506011840789780536690616122512594,3723878399419406515654096590035,3773396000105323967916474635476,252571493743627527547370546258772759766,270826834600862953365214423,374785156793719442012574937,3783299521305122770040470344922,421299188261110444344671121422022739196024544604284958019431601371,28558900523671824005096054224491740,468280382616925646485327670351186534470878,421300192842632296295466762189778822569522297436898986213608690912,421300192818097400403076856954164562016716168415454540541362869473,51428123617913723785255240751850064479397599228449185516655842,51428270737485646910585643153164670909079226627404915142464739,51427657670423073676114121497991931213056193066333855365895396,51427902869707785519728871077232569771470408291315199970809061,421297581396640939651289031517155797519990646118811894012095403238,421299188334685198641564573479248138682593168321805676804930704615,51428246148714055359060890316228102516457953425666203108414696,51427510505950166497885054192164617510250036335524634952635625,28272909956301245547939690804338302120959926242321938208013034938644206826,3451282950034149495559705982496287855424355003103013153614658809009387,28272909954653330142085614125244066215111437059105317161160638490659951852,28272909946428218007808122143377306903823345574524366018977344068432860397,3451282949029543435824920520860344517389230682155687066405734733223150,3451282952243910015712928893928152517096058123422217823361627847562479,421299188261110444345563173012687907543959784079944341069983814897,3763492480381408751883483223283,3644650234838908650420291540213,30108185147923100734710,32174472685761461818615,27451601799733551109368,34535655966782998516985,27451890065298370401530,34535655962384952005883,29517817271173190391036,31584104809011551474941,29517817253581004346622,31584104822205691008256,33945288085635041662209,406215605132538870822868226,360275537912893099765470467,340930363831959589640279300,360275538129070279925765381,442483380261475680100226310,336094069753274360757032199,423138205676134613663028488,3451282953649882724724564592731101687955366122857824919370410092303626,309522350535479910311269643,253902021312832249476519180,372364058473490014717515021,454574999821002981101966606,379621450313938522672108815,374785746963422407639733520,2971186666981249111185874326801,1257898213499540007081870234898,1198400920284492276967687263507,3070244848864345375677988148500,1257898213499503969488221246741,1267801729533547841065361478934,1257819624170995367112986006807,3763491271455336935668464653592,3723878398533908715125376587033,3763492480381408787059264886042,3763491271455481050856539723035,3109856503562975099229216085276,35049271596843900279592537636476190,67796956609947007405797159546214552863,696981374102595161235098419262847787504928,493256788495342665231176993,493257378863210619048629538,483583611051007752809288995,4278468278593876283036271449380,4278468280955347790035913348389,4278468282136083506145896502566,4090272371908672979719595070760,4090296556919147956344774661418,4090301392622498481251604567340,4090301396164705704361229620526,4209114615680069486109910996272,4209138803052015969734732485938,115167761715,115168220468,4248692427096181505826641581366,4248735956100614165207198209336,4129915473879630650048376542522,113023030587,105504937276,475112864947218479671547198,475123491568991181428036928,475121130313705348586345794,475123491785212348228244804,106578023749,106579531078,107654649159,484794307758040261008233801,484794898125908214825686347,489619974782594029768021325,109799380302,109799249231,109798987088,109799904593,51427755750139150773044348923364857649965506182848606301492562,51427755750139150773044348923364857649964325591227888890189139,51427755750139150773044348923364857649962259555891633420408148,51427755750139150773044348923364857658428134494103600200848725,51427755750139150773044348923364857649963440147512350831711574,51427755750139150773044348923364857649963735295417530184537431,51427755750139150773044348923364857668099541051020633598498136,51427755750139150773044348923364857649962554703796812773234009,51427755750139150773044348923364857649961372797125004169745754,421296175105139923132779306380204913888325676204281481849612440923,421296175105139923132779306380204914046782001232810168034769409372,421296175203237601796062084285449841329643725290190373942926939485,421296175105139923132779306382863532357049784077769514314208548192,51427755750139150773044348923364857649961373553729741567989089,421298987491934626952169613121512752970627820773188737530204165474,421299790960956756447307384102558923551929081874757686520659744099,421296175105139923132779306380204913868513799872436938934259029349,30255578934535570724198,34682797512225863112039,4863988760683451754,4863953572553266541,4863988756925355376,6277772272711694264134328690402993807360262221068088808819,3451284597949457225024805004047305863829313283151962440961549254169975,454574852247070182097589625,423138205676125801732085114,276876482852898319552910715,499313224086035353103996284,421294165672380001581370741819541274183714375789523978447387268480,3723878398533530386369204688260,3070237586602510439716138194309,285340734711818994744169862,421294166138270621183731070494166148782665072011224346031205291400,2060145022143449308805405611401,3819512132756706699,2416735833167861145145346495884,2525695107773648276458404779405,2416739461273719756116578145678,421296175105098014938525835221127166331409152841281784780361209231,231610021632804523140542437862397421848992308346383257333874171101556463113616,3070293205454462146271476520337,28272707718851824614822197233724667963213484443756530289892160793396286867,302267467019820483630142869,26861594155954623845783,664272391165903886098524722651838063973785,696978715322273227600782983254887592301979,35569592490168375711133,421294165672380001581370730930505532713683544961536536232757990817,303476393019605481078003106,268409573888093128766494116,411048357058066173695497638,19797929666752836502499743209002409,297428516934256593191146923,3763492480381300689674970961324,277154422952952319775224271699651990959,2535592580064181918812093322672,309522645611320888086336945,277153449070441320806481346283101099444,3060342538067312729345789695413,34388838702500582397366,77103986340849304360926145442464535991,3060335275214119078536250463672,1257869190129599562512445380025,167497819305010603394005205443912570299,373576821215865372503086525,10304612958346393861710747389564352,84415389364680805606876328701983331778,279811905220486822755186768686405522884,253227345304788505297110627480798631365,4209121870120412875024507344326,85080409565416876133923917786426349003,25151386309447765522154606459917772,2387036148572477422148150040014,696978715322273223973710376501422668944848,30845766654107052021201,25475944474770040463735065636935122,3070237585569438710798272665044,443691420259010822885676501,102285612502,25232525848965277569521101042521559,25151356591633120091309052928169432,277153449228916991009379161167478527450,16770857370669050256152377948602193532389823965,28484961778804815500767,508966625503837137563948513,1248192556024252897748193200871352530198125431272707566,24339961177118137820708011818653173,10304702164988673919436088834692599,304682365432396758633715192,10225193418950679738368486608411029524161315014449165440511]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 95518249310417046267228658038739162316456427893846948554549159619672537139320557412105594539732650783086653089293646382242706319017099457328805761677152567971961036304722705822759104661485743109614381270221575497987033369632110290472536049466517567741765149808929459851180851916630513288849926024760700053462218339742125035589534619085229986669625760106794041571898117276735207783569371735134819499116017641034864271142285012347465256515590907686359981423901867493510597878250509873350369159891594742712639915669198810869224759466575632200887737450438872580939858588255917350651101166295681502065249528355647704243967432544594648310130840628713569836230577356800117700449767066024963471000539890420915176681143792316705715175988413874061971502350129734585419253176490888474443889760280993459803656671451999599086651066649938556371814359398055799934130118397421051922178734413188523420471654832748202269171855834521943364652684402943613793706573559326719319899207372897241023411174410554852005734489528764888754192452535661869062078792219196335576007240389857579582188981338081722537032519719940587855693591808841903588304195197883552602009954288366256044044080852557641867810769171665395137217890128189365589647507061613103177774480724660607773678833689927759600125449256990963182066073647653977129071752437721781872891702250386028732994829206914298109112622361616619028991527642389591750280931406988515991514058085991438837334816791879294445304125254939773821137599839957887098724156451086588623053736028383338357670816768243974542775430361031158237756482981626905902012690905055211519620593052859206534838908156779242377879240244952497396947872604579085321059849675198929770766993933384526231556543162472653956227112064061242974541942313954119014188897708376249501115672130927791992654418075295768959164485460690119342675357941750470285440325291028862370262965569417527166973169777006367626959260106394873008756811028225102512467961221937180933867327896621332470063805503597998574993095064288624363405295327299627412941847388153037162182958529432807479859503911181042040969585053509684999466166719458239264266585927581320395640650087412108224340935062838825523336564971151714595871487172794246046405103290594570828319475662720418953621621867535814640281708922795097415753509936393667693131047088189668688341411444031613981550030395004969137177781964771873994761593796626275710714422803693929582498356069281229249297149808239543074684290839710301093263664397139761485000651251768130270027756472902612362854033442524659219133257620326177320021085111615423253000973247854844520903046229845438911025868483370254177205005365523979219199090531704703040024690585051881976158456230089430082108349423867782147210646273277274757045108162108536918099520906781239184604967191402584741380552163210573407439253886857902741233724070469834504833200160566218458420026281806480402503305562957199746275406971196285931965277315476756320499661720257906842409452982508839714980150278278276933747251115325489047319451459800498429362401872379352516304418487302721530773238031207071924119251166587419774331129273976502342827888338009793501642932093945716330352956897682163812936250631128715292437007289183361373028823731831606843769329305410037039335684188512123615169514674978401393426347834277086261456126801736002801733858646702134862741939604089688169081853063876742404180137865037531522006133040058158245297361670966935501420678045535851487752432416770553722399226939026978375486943484166450862862998445935866397839422471915990971995792342907625365493906014772652579497365175275755741682487326671212285492873570052047205601127408714373974562420950599186767096659515987470861471577343899009540001977856363348576385631463002987822108045461392512372925274612751621447768958617661391273776461645756380764814998955010152520348521470731257983835240461152392857965968489372196556667874579752613206047989239546689234472494727373852819655349771878879541314443304080412996166819222874697745843351352983501849406820451405)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [1248192556024252897750059400435963356154521565572306432,460609592719251970575701505,10385851615280202687426567234557444,3763492480381300674281539540487,3109856503120181183861853427208,29856974723800044570495395517994505,4159633292952730481638818846219,244588337076039802588686110220977739276,680636517184281176642360187802761217316366,299849025048558531348534800,37192005138780329481746,2971262829455368706821523379731,23041728506159402222755218484008468,5174273840196140618334971227265175119138002453,82955900438,3060299007143878265346250642967,61149356139072222536005628373580256792,82955769369,33649959783549092664860,27451601799733551273501,9898816217095866442381053704082976,95841588769,3060328028448395935792596391458,25476925075615843523729095710905892,3109858921414632362678089487909,3050424501049698372588841571880,22717170333585195676965467746670121,4040787420632753455921579234870,1125473186273193690495435806302118689965776031868655162,304682955637978972663486012,3451287888958547314579506061802711287818328096471963602823584402019902,380168002392596665094567311982422365111180523290695237,4107742508908418630,28272950379765798892601503704268914100206737836559709797081695064402335303,51427829309921823778619594004211217441645338750866866777790025,295012731672674566862411338,696981374102783328122250460749541778822743,696981374102783328121069797064632454518361,297428516934256610371114586,2297893588806168727225953850972,3451241805188136987921096901681737828998818245288741187396633076078178,36455018197933184128617,51427657670417958108151247834406072037860261194317385771685482,696978714185903634628921937929201616295531,28272802101705035929474684672028956923862284196131491097595294253207950958,277154422952952319775224271699652515441,35126023839124121130612,32764840562511371802230,3733780701214464021227248096888,309522645611320887280113273,29518339723916216669818,1897365582356217048987715376746872586187055343617594269230322163165686146060424837,85080409585228759254296400410623383178,309522645467163914541176460,13955308070362652726132898336478867,3109856503562993133419739551380,10225193418219527299371861103900852836386578946086748231336,3783299521305176813237878625961,507767735956113064852330154,494466304106294118318151339,231612340929677324151007319523424968632741936184441169981460431226170059429551,27156489905753658496690,3451263203979461653059821535891742908884519754186330045015163516393140,680641835962245996215470781043838336505527,373576969978889226459944632,696981373615926269470915442552304879703739,231610242596570197457756038771720317412070814589632506825315995592501423412924,45676966728519847455252540986664868638207768663746,295009779833293012843763395,337305357765055501694080708,67797605706495997293460516603259197125,5665069925587676673362733793092482113867028187,28272802101705035929489657755991179808755908969337532552815943983597262561,270825064307981805053515491,58490900147502390790198005455315539684,22067737067318784428360186361943781,85080734133484510092530887390011889384,3060342538067312797528396535529,85080734113695610434880810926969329387,2535592586705766442870347634412,24015403004543931401038843736168173,461828554846816746537981679,290175255524937218701301488,29856974740725743986936139279144689,2357324384901914691888170342131,123626479682905264308842688850356737781,3050424501049752422387882268406,696981373615817302942164531988236096935672,304684728399169200084915963,19311171596153290128352630305920766,9817280525885007812789975659812608,1238086335986491268133580740353,35421784130496021436163,24339961175909212001093382643947268,62276107467147748232643990811998510291053158996045869745510155,301058541308287839143499533,51428246148714055492865361507411841365672263061556372144297742,34093618750726335108883,220049882736481432115582740,454574999820996384031807256,3892234614885201898028365322010,3451282953047575197263981803443832013766885140959564306552127795140381,85080734143402544010713867017989527330,461828407020607583086941987,273244834714925284021344036,3763492480676610735434146158373,3050356800613450082206221506342,3050424501049698372593137063720,24988522910625383073479552463050537,4050661917871631396599383660331,3050424501049698372587767830316,24989077562165678022353925388408621,309521760167550372834744111,24989127097901136785827552086333232,37193104124837518546738,304682366206947704148236084,188758245887610907264672341348112570167,3763488853161210035830299432761,28272909956299839280943633143653185027729710211650349939005071383870740287,30992779768966032109407788947412801,421299188530856600493811362105822482743982355615501305843823843139,261155133526676654541412165,421300192842632296295198984464683438387484500327021360497250178886,20446580490833233284810819918600009,23204334450932379557535878146889547,24340010752750362402902629859858253,74445774203715787254945616538280204110,25475914804104092455817591959492433,3783414369257986177419018442578,3783433726238289540885537298259,1236242590072362054636626701689802761447978099730356067,3723869934872201397276067010405,696982703330798934589699265315005591983974,374785156793719442013099880,10385792168764824173152388099905387,421299188653444271140732802936722090735639167602298734445555783536,3070240004454149668973682399089,24989166711981803550128392893142900,24339485793635942417321298967959413,80808417142,4288337944261762636880856684407,224882634734066326877935480,295009779797257610433042298,24989127097901136677734560738088827,231611126141432219679491706521951936793958283238944987318715213157349026862972,577178715886279451109385750502753301632894,83086161844304760256977487909752543107,85080896432393560500852723380489983876,696981374102832885625458337764288428251016,85080896402679367025142574303210149769,309522645683402684265076618,454574557099165003281635214,631635859755516942799583184777927449515921,2387036148129485328603557599122,3050435381382074904257051629459,3050435381382074908655903446932,1257898203758920411675060115352,10304612959555172107361791234578329,10385851615279612319558610195355546,305893801954896804196718492,229723357652873638582654882,51428246148714055180540591193673763185659524986109505089476515,3070233959825051595825124317092,309522350427382521722148773,421294165672380001581370676481339060246538647187048307667640424359,44214974365898902536844484252674918008472383723433,2535609513438380704522493204394,2387032521352044518912463148971,2387032521352242679496432883628,2416735833167915194939288623022,3451291181574649071044924125247608343884923120093230401139162328504240,3050406367162404153156858976177,231611678348552994231629716741489270786749400607078401866862822999933309589426,3050387024349290319090063022003,3050387024349290319090063153077,3367345621852282959114673985462,103022634194344050489710086921283835831,19554233678300153756698561294374843,125627218587289243271293650236764362684,3070244839271966386558696986557,23041778062448813709110373809428414,23041728506159402168703226862933952,2436557382677474330519436203969,10304612959555172107361790160672706,3819512132757788611,479958309151519384916858821,544511608499847795289598624654777477371848,28272909946428820609583700557667442870766064694815041269043511036012828617,79761955851730530245056306885221881803,9087618902005669670419954672146381,391706724553847431879595982,10225109599637741990550980380364518357369782053277582628828,2099763938661282206735015778270,2476144861367676229619079419871,31288416254140858669024,29856974740725743968868964479965154,35049241881443712377145271124760547,615300976753017211059428764651775691266021,30992779768966032055331598674663398,3783298311641361266700229253096,4413800345921787885,3351078359224915951,256318840042486368486103024,3070232750013770233668269217778,231611678348548056110774485639898848710227581030563129925871402981769561937910,3070166259093691409269766526967,295010370201167567222085624,36601619197035313534973,74445774203715786664649797383481399295]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 7036461948726344043258284944387580009092670861223173284032789610299897321383934617345849201295370047432938405051751559572258498476293371305658369981422156471161359395444780217285645830553029201285268192471646661967809646091787671509459294584719306967322118320519429175060508896977233397460533032621784939053679864058421759283937982278816444463940360133231126257750867929011387384073128058271910984788648112393561104886780585093201736572835143463284093158945363456388110968809676276852124848325597191492085852033246880274369757275581865146169615984349268042976400409311933934131889176943554031064769208140140140013939657287955751909346925644990151939059300144482192248214017154015252984744945775148802038373494117119082367671544811673771404661018684794530223316197813952142150731464940812906738713643040807497522097210447725299319678748715461621242822453930359004414604666559209088254714718101006586619136126788916919944391763715173899159857798711903174912002256886943146962782833165733393973506655126536905263839912694462006478055955110394618762538730978734044130939359237044575284610392131584499419535609693797921693177958974860522819226896213343323478480410603161388077872467644320961380219854146796263034247175490402737511796292339282836559456735578692952711122659766210738244820006900974022260503616796348474692824926610391107320467184272861496157709159316027913080953174654607401096977726759818863738350197431886747660389053156828996061088948210015426383668179742607354653160471303880223924953517536001489104840758470866003818266054610931624590539202442757334690733981585596471155996102106509704122038549056523081714586171590570151484689713533395852155813112805321974283172490472088531895895478566373107705569483160363570437092267562654539089111945397674172958869673189611014423484311512742350676566011397926336927659091817814856427632490725035556689482059499910131040884725255811477921161414042039716480613638372764455343399381666073724524712250796282281835524719956687478149060352141104678967003099272471448383555080445431307707296830133197029396597591806572925442663017858650249938530741876298910993092154961982480692647779654701259812081866406738569419326321898125216106994760158975574486901908953044589933415926816103734741293223527769014392514311615669124964275334264424842427129770493166837337567882447572699849600190403626070683241214034834211924388414486573333001092245547540575076264723107009135833953804196095949644017059729184681441380316815215626740492570716284797754751117481822178987863310266733427153753096531240317351772112262120584903358378018156558415699172742358677057466832565794790638070892450433464108483380827662921885932106427944172137012040169759973739270405609478184772456240263292007293881355346341973432957265844901771059553050409263450427871449144182523034324696505596923377937465043437943190159138656642433809210090710954033419981281404875250933330475397893420184624835977876056813187860430188885099566443953422103773921220771130824250715879086566346050929273700892766596196160380111906919677459991427561289658906022193915167933967908936159298287827787102630485993657781006235755774180291825514381947212866144161108186188677539830807320912507549177935897537101901567305694265284242850759283570885001668224427606789133423018326867846669782934857295614867029874775139456416086153944380627601705688792561818622772999398594213696589771651435908409131388857079454470493606005237417628279291405974248628591828464753393772970120941820872362009517356450278311595688648584119879610291171403752121620615595700845098184261878297541767170039129510117125695968273034391244757108727236501591991359001011740443787130003158467016)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [24014927624686742370886763183380486,3723878398533872664338930374668,3367337155682124784364033808398,459410703171492704633395216,19797969284462789789188843412527121,3070196483124643542324197758995,10385792160306032874741118528526362,27585225986602111447124855753578524,34387757689040325974045,3723877189608053087101741963294,34388009943404070901792,3050424501049698376993330567201,33507511276721658901699567054592034,256314707251099346485909539,256319134469677043489347620,270830671523630291931273253,33060384707474399074342,10304058361208794047365393947498541,4090301392622498481252409874479,233348511491954676949620789,12489468219446551586240681779738439122672031804,3783299521305122776650427078718,24339961177119318538453712347699265,22717170333585490806856248589948994,253907698650631610280138872415893887045,251485055405562098671294537,421300192842632294833697347133780520183804503314016799358016460879,3050430544645670673623737473105,3882326258719940343936451811411,5709682301696517132684382637595283649372756057,37192960029470452226139,61149356139072222536005628373580421218,39881383658228796870685496806610442340,3060255484043646857000322865253,3060255481682175350000681490534,24420932359207715757531639950383207,304674691586868692527749225,3549205980934084714,51652612997558112589931,421297581494705686296750540928790994793541330232859561775684556908,35421856282648058959981,421297581445680796958060821906883905281032435135481266972474120304,442483380261466868974721137,459410703171512495842433138,276876482798848542256011379,379621155166037737070303348,151133585935835589569190005,459410555597586292834474102,372357417537512892522469495,459410703171527889005484154,421299188310150300190877927559916316353899465170320645579820931195,372367600176287969400625279,421299188530829658075565923163518288263543987611419079174259644550,264782796915679820830972039,251485055405562098671163528,3525789856442185959491767670921,3109852876490368361153159927946,3050430545678850488933465331851,3050435389646198234874783766669,1109328479248702872074074790030,3050424504739029172934121658512,3050387024349236258299932612753,8600633083084024112648552952436882,10304335654941447557899518831368339,23122858178429835316226752189700244,10304612958345950833597208045688981,29856964834787577992600490628913302,10385792168764086267347447485274263,33831970449157917228006705197619352,231610794817169299035344957811425416200329542760069275475339829537677325015193,10385792185696870026159227760056474,33832327020622881016240913838643355,10385831803403870788840456084297884,23041778062452503310179474363816093,3451269787805692430040620751429240941355703509636424813038328246868126,10385831800987052239343518724790431,15091123008167146522075523541244064,9087618921352024811390322480584868,10385792185695245956060604315506854,10304702164991035931339861804751015,10385792185695836269885367168309417,25070296340730316931745904729921706,10142205168611741242949953351456939,85080896363065285472934564519535351980,84415795567515960144007297550290393261,85080409565416877166995646704291879086,85080734143368688774363780433075673263,85080734004719403193737504735049455792,83083646350101410149633312073175144625,85080734083962073113039159651401111730,57163132643667681455728475384666265779,70456386216586847059251190246918002868,83085512351595613066579389929799948469,555392668548685893131951695983097139042487,15612209517943605191394862202922440310777485496,15612209523925131172426983630989572082039036089,5575801602602520441315007444661238847437478074,152367255374054305724008349510814931680996633024700,150908519295942633622635095421118501153317639133373,128617809089700860333219428829049656055407378110658,1137445807864647083870656279453923267145172274601892035,1248192555934793988723529972610682611881254232887859396,1248182324174529051580930222212465619796093981994129605,1017711554404873293105251045721857102048736365873600710,1881862311311949374133654460615,2466238922018766147526603741387,696982703573979861394791368157268372232402,9317956058758073430759218042018397655946250032988809205977,1897362868810341961003824198233121315198260417355870200236309555540014174271609050,3783299521305050712457708673244,1897367389730066703849729677314755794784503197933450322058110572515922853692872926,152367255374054307590207914121640978149123480033503,2387032521352242677289356564704,231612230407364440821862196689608951754813155110252435709662488917824125180130,372373504827760416759912676,249913362567718171992340805548128901349,3783433712071100011481518774536,32174472685761461983497,2060180080992452322434877004043,281713808976379604833343757,279289906552890390252820750,1897340250737958820499075142805154893581869731434301711773783863159478580795054354,10385792179645156549684050672261395,461828554846755163417286933,1743213026026380914029173578006,4732914998774786174646131221491353115488847136833125292321,631639182581701491216328069953291956656418,1257898212318245739056118143269,10142403264408420504685349713516842,3109912123743038353487761840427,421295170842440009811605605532917412479795084546459284081977760058,204719610611981313057817560680578193723,3070244840157428127491186432316,150907894869622587603185731867889738111368883312959,3451289536070140759750019345534288550882131698479403711985826711640385,309521759915322405422930242,430393531643407235837729092,34536502762275232356677,3070233967941727076852239112518,372367009952535204732901704,374785747035486605189781834,10385851610443466391306522017339726,461828554846755158048348496,1897358345350612743613994227243043425452626119441634127725837342601374670068291923,691528875508913310793031386910261880494423,2525695107773648283055474547032,10385851611655196043942966307625305,3783299521305050719057461844326,85080896392764965935761155866554702186,3783298310312817347042902776172,36602663981590121453934,28272788598688209843098880810420022569102297389455616599199596889569663345,229721881895328943919569266,28272990826265808292468492466947368324777192976831950975089652682497890682,1101550599175946048341196394358428996023211274939144573,30911541116865416832086569659439486,23041778062448813961316353404705151,3050356800170584100455439964544,61151628056158386069895997406646704513,64474454409112587928727811650118031747,83084619905766012650048404194295683464,4169484819863274087598871452041,10385792183276066169276841876658574,379621450331966117467986319,10304424795087642664599623622662549,24339485790008722218605243905120662,3060341318957683344359503993239,84415389364677179124871669957140978073,28272909938199691007554007078736348821515830647067879782708036872918964634,3367308141019678070733075487133,160191284663678515975019082395018631583,631635859755516942799583328910709858900384,2386996251363792715008245799329,36602663981590120536483,32322569069099636365732,34481364113432920647118142201960870,275666374063410497268652455,275668145167014355499391400,24502408684908899884795727566805417,20203696714369596246749858442811820,291385954105731089848113583,2535609513290770771524779252145,10304612989779055503567645051754930,1257898209957062497617000044980,3793203037191682791815397775797,696982703330798950301011905231397888137655,28272802101704232264248227153944737188894186789640528463341998503187356088,36541644760454203884309822994275114602099519560137,3050356800613450073411470662091,3050424501049698372592063322573,25151445730569651220407800007072206,3080149578991026780494838077903,30587141486457203185341765692725714,83492837843,28272990841080372240368780532867073399819698865512812593203129341270989274,85080734143383198392956350007671036379,279811905220486822755186775288039217629,61151384419650298246720488980674386400,231611678348528310055939502608696117368728269876778667723245061495062914832865,51428246148714055492751023973102487167158990507376207467551202,151133585647605209121987043,18174950612805065815909276160727537,30830500685095895032000235791358450,2535609512110035015828619401715,309521760167611957567560181,911226636316579251469062347257,3723878398533368230394339826170,3763488853161210035821708483067,5441708538730242389184683298019693400290630143]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1766886398902084362659742848772510404761268670101491100572444249223528698066967414328017700874219491360212034406714382732596565630134968641613088612822545818775222873783681841360035287972578463205274242497584254407764045607442544384960144550930212297189379050426145353277951585500356976810793869590580137342394173304874164943950895638702083824998888069015192539016714601919764283652451717867616344535248982384438181375412479596275617289214884516256152963132288601222443670448863627722459295124741958497372110492651815873912137986311796188050302130877046618688453116563975137637039605583956865949020550584710248952349509383690545307475604713862064783102228349729280388335067450612899355152749464013563760678974483355674531198273720876266421612101077035857151340787395701833332178327848006393195665713837388030223497019579443607359105295078824173533242161317724221226841319570288879897246430653462388880338220551664870728961022847454018167779717214676115164659503906765052338240854037938604002236037162200359493205492171137952865377204007666997309026972469871549762270177842316284019410835495006189006942399855697727584256083836464768810319256332022724375766180508183552919495657988896861928448832916512186038830244196954463097017465418051625271222048431650935200073135047148432483393997751323595183855550118491671613589103925585245842956749313651929239209134262876151726495325676238264766313773931070443193875159527207110918326515400132357592025108759320751069838633341246150264167170868535713353489246915697824219286292972883519360056615500435529962607808142040938607238705084513468292865418284750032191765171839513013084480739144190136293947630234402435271303644064910096180886852204041434587050336027444333136835162282185303641474599645297905193461184062589604954998770961098608868205912335670574565040584085836889399825425256025936079507476239892272593413443904630272772575315635143827448781680350553007642440748909848794976905758099030916635809379148976776426155229170363977884656418234373863260006763347127533917652045058292320726361913064745427382198996030920377834604888159069478012016533301612950160456215014689456187389654490090162599074561863997720466770928092446963282328649450544800732843761288468484024842723149453648228189744145789216507069852091726749648251875071800160980036951965293499907964474592136917424289308343905166435342948470438572350952696717874406485826559506833802940773848200928576511168623053491058123876494996433674307127985034101362852745084258391761595198456084400193885262628726598372477629053423968717284853581524321263246079155418578556914524813511132458950328068777633347560157898904602731855768130358969959755323058862340618177170401918918362771159726853392992908837300292758098508099044394809083194935426349014081510717462133262124826861735947297956283640532081224549286375053339442602288774704552104417516731996068997861578218652236671236040261467415198244899905283819752089106155095305448087308989012238923308622551589542287613684952858178433410402455528271067811945145415407566858441341108893581324062012931098282089394996486328956033288286429776812895804451405731190566120901631490331673709791328445767821894287282506358273489313543701179335430083684200023521532566099413998552872924194968624918462086107687761420373270861018739435516887964109620533639515883735649885109488942135643847827300518668818889102114180567745455611720575593140096626889057390023622203459713343591313200149824028592076819753323713735412821237520142927927132715542657917011465899896393545328278331304170856369578630860034384131456836209518620780010324263505847662305382102783659718381710150618320778915048847511086091439049490079400740356403636137618937802774544715926554429293152857555886431698)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [22067737067318341706502417332705870,80808024655,93546096573944304349039900746676180184213666241105,24015403004544226639022612706073191,3050406366572054293003138374251,3367314186239072009213235206767,17039707665120274088873382851348301961787218544,4090275999424091667344141687411,3070244840157428127488770415220,3050406367162404153156858845813,29856974723800339592247008747100797,275661946304400851691805310,3050406367162458202950262364800,29856974723799454220641849069542018,3723878398533872686337485445764,9991888207700448399218985484857600946503326342,3070237586159788581946303748743,202923423614753538317442801607543515175438318254704864881205675099075686977548449952766610,231608916935485178531381145338085502737708703723827353567087371053826207521427,3109815400085126236027799640725,3050387024349236269293706844827,10304058361208794047365393947597468,374793864827864733374978718,2773169452988929417928004311714,28272909938199289150413367142988408437834442168097276887147152987558681252,34683914569881133914789,3783299521305122741461758974631,3119711666549271614484414110376,85080896402679366139698865363563616937,12783590491921202609543094908909058034480556469076376230893413975744726258927019856477520176290480,10304583293725074915864007892966066,3050356800613450073412544404147,24988928990018150608837075683678901,295010370147117773816502967,261157052420405884562348729,35445518505226789173772000868450691403577003547346,1531978382552167122714982838109956655305563128985087401402365416948630294358932268931084327636,17039163288443426074002181167300440294481140438,19797969284462789789188843414657751,3451289535869101864727300163485498317666879476965835685514451327294168,28272990839433260475284111269436207635734610222922926203225133947959548633,15543241090886109733213870195892009007041812253130162724904901801470925669166199249627,231611678362032968368723113602729920581281363763181342017945348440466134047454,28272909946428218130437699890076278716726923769154002029824761832634489568,3723878398533530359980925164257,3109849250008075445639591140066,1109328481019049873395005070054,28042221911050895465192,3783299521305104727055732284138,1257864358263297914518566247148,128624633983424574551147841604515216811064440691443,1257893376614985299336512183034,3451292827882724460220789848410403504742418277869875629607713569151739,22717170368644487329777069427563260,3080097585292139445687642135293,148890736813886200603713636845665295104,2822606057120726298712267987713,3783433712218764044851245456130,231608916935485178531381145338085324511437475132759199456099361407956334811907,231608916935485178531381145338085324467877343103687868336855147460086913440516,377257188291312269121434793586084147534575160776326834921130172038320675298053,646734718537692028766314677153705124160563151254040915365582740230,640152700308407204597694800423475722140632207791506595912188304135,659898754996261677103554430614163928200425038179109554272371612424,666480773225546501272174307344393330220355981641643873725766048521,671417286897510119398639214892065382260250009754807634353518975754,651671232209655646892779584701377176200457179367204675993335667467,659898754996261677103554430614163928725370858695372575310078712588,640152700308407204597694800423475722665578028307769616949895404301,646734718537692028766314677153705124685508971770303936403289840398,673062791454831325440794184074622732240286925104178193179160484623,653316736766976852934934553883934526180494094716575234818977176336,207399332594188840550414475654238972718725036132930684815819296868582528355518828001827601,1897340247535494582529074342609594978799169099557692663661578746838653345099619091,5500250414264402898113652448395799613017659028234906496590714053237524,10347393257868246860949798420786732511055299372563249775240737733779097949531647637052692764334869,231608916935485178531381145338086350536294671923953008519881936133292241918742,231608916935485178531381145338086350492739194789173801734088077458956416654103,646734718537692028766314677153705124873695202768440889896917179160,231608916935485178531381145338085502939177135185202947061928244253637568764697,673062791454831325440794184074622732715670408332761401798808509210,25317301342064067450001767047636590346432001653027046884960060563293441300263759649563,28272572868101218082443987468027906597171751724090251366529328176571751196,28272572868101218082443987468028048176571411638158450852425797361860516639,3451241805188136972954588313968267599678968909473578350668603838077728,21371255154730555274696610049401317572064894588522793959226773830854573609434793319201,231608916935485178531381145338085503004519325813541856014069413842345378650914,169105443390635269104450042546933743448196227685301858559942240691650810427126976702716707,231608916935485178531381145338085324467877343103687868337592981185442183519012,1897340247535494582529074342609603383058075408506378944620886292181889487590333221,46051902867591829726737645701426287540841694658511523380365738332404259622,28272572868101218082443987468027906597170372500415655019210981854461336360,1499385806930815345334687707095406604728715685056826537073172154812159641631771499009585322794,2466267943766762339862671661867,4090307441384135643054328453932,231608916935485178531381145338085725946634437565904597358549096790118346464046,56375556011562765327151,183777976978065778931407664,28272707718845998753267973263302474160902183745710061041954297042004613937,24015492194255641885658020816919346,411048357058066157857315636,3367337155829698736953710189366,30507002271410832065039536137476919,1897340247535494582529074342609596440077739091437669439012510807217750003845045049,231608916935485178531381145338085324511437473591177218871582333558629083585339,33102090922442304257551995165154109,61151384419650298246720495578549459775,220050327223967961865722688,631625222361400860412625312357990850501442,231608916935485178531381145338086172026874617037108543403205473727158318996291,461842574390338143584492356,25069929847608789446143348895849285,673062791454831325440794184074622732240299015395392014198933494605,5709682301696517112872505862614483629014391631,10385851610443909113157687534590800,3451269786198558181449589247407747936112813085893028038067924816010065,25476925075620418874800293379218258,224887063754246604967484243,2139417916241204947792704412500,3723877189608089100496201882453,10304662521891426120983331533134678,1709784646780773366659653855012436197448535,28272977318318294640924489546931502153085674753479073476895594164123507545,2466271568626570575576516303715,229719372543494804548066150,15543233679285011812193786884172114961064381226281977990111353062310893152918297287528,231608916935485178531381145338085815263952766078880976252851174389581084826474,85080896283817785163665322033730820971,664292329748109851069134687919590429301612,372361697218184384223157101,229721881895199168527571823,1236242590072362033366382571112953186400325769807600501,31732093114755835894646,3050483738267285536828725959543,411052931922660649335397240,231608916935485178531381145338084610707897438617487085429936026107397789588346,85080409377196797426483078911920741243,4040782583748739252703300098941,10385792160306032874743317551553407,3367314185206000234111855008640,156867889680276666048048673754070784897,2525689066538228616156698188674,79750578218625104118034003159659976340392345546456938649426820,69999499934071996772264923356426528086996407498055695419589520131844343521983057114370378762125777825,64474454409112587928980013229250780068,162184315222353895374032518914072779685,139584067074203104845741877975860843308465526873000,229719520423795522978683817,2085376634133427448864734889298414429510575,1236260493467419358197374964259120757798777013348834228,3070215825937757376390993779638,274490611761449387114373338842778409914,31879288760580645821372,274490611761449387114373297056504290239,8631398053891992166236053348133725902372215066557149289412,309522645611279106643565509,1687985307406472212181922545690290837593033,37193104151254522698701,10385831793732464285973217432345554,8296868201186275117110015442069693453113629657,75109576449606548619117637523169549274,31436620943808122166236,153191099825522096555477810606235476594915011358535154835674021129137502989550132738005981,112906711155224912099422375519158583611733046336480,1611744786582818719647028049236133304998881,10385831759876343176705040727317476,631603954388920033909855359428586725710821,28558900509164714169720502517013479,15543011307810771620078177014682396834822811695763489134890035928903648716139371043832,467949933080187890689754868464335018287514069671511691775842495171083527962044853096491905148646726243821284690664447]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 119391016591966114004417281747518617786659558964536480312632991170284293530701996329671474236767376322338118955760255466706439804151714994573483487491540220649286901595664163157163786927541501605785965682567717177879339593451291898849262027845914369292574228956517431229413507819012270391772686053244196216714982584316574110570252843584086573651035317214346217591086000461088642276615764191312651892090568346619052046712541794006544308276371844312638852378876661740766329405960637462614558920561047163079985172801881542969068809020515867942456587200543937214055591949862822239750528209694346702571635979146848863915339665496911292230339624183227422386303395657814898289421689678647759670774579674002409626790535652939604575230725490790478691321836396647486567863733585337836200583217819512516410427101113234342524927732953332355946950611793234355655150909754438107839729307815035356837218992605694382832677696777947472725239324576986344683906407999251637209531179630554071228560647491014179257515624013753155847906789421323988400441740740550628173523075545737898121952542728271770246854479393265530498913780572735320406279607135897475059909946115075983275296260018828710574133548752781044505761036745748430320806299823902425173380819145316060420513902430511655630122995634396188210046316368377603342903132851169252281964458516543504026929827885706144221319224043044325035114804519808772904939216570510975647238652833334527852567920273608158047135710992705559015017778551849407288127095055461996234007168750964434081154616259713716293027753560335716236366824864026072210694201654741693298164194636925057602314503851837420592646031351252929573755715207016650804218277587748297130856419190501420181430502713955159885996728717493619932971280402356546694497837876202340546495955880149680059297542792916319609494390366785143637753913559660323339714311579519045527571722842987125624861294654227952786297781336901107439340305787882918291527691650481540704335144690584403647764166912545151151880213657414401044634853101845294547109242897173517184491062495298238624968004333828756828675042830673978474394356209916300826020053550542309976447582375455834483784275724392590713398131462574038175044029621736026409502157870937282139920607963647546821977486708935603004326259356183754104858838730570244201134482784872241420950214811969937804275923711547742167492759550970585855165897882144729587008156949102032054730934623619749262589902594542560162467678700351139959776217573329142039673051373570738507675438634812175378693128745355592070818128216298923751027263054927745699533278484590729425224873006911847850254985110343527615954962731456948460342077071425372073294008627146260640951719945373539775613713794310415902896489699182099666497542811051382786627837979458282617918401364545479679151831630083898596737247948743614071757362616403509136771501292510945691796186022513634317164564647766848296747683139553941867965414202662301437973185885761171514049837376368866894070762467405460447304078863303441120359854369065622237902160208628073710025262955346407386812759323869231969405184787768884226008169817705817793023704318825351162626096707277342916942754403814177094213731168648226897099644991877294646157544070297990154391795804674149999378272922806291994350979141524024375558341820872854690932481298378936606772891716832268956384088950402883926321543192734967527315431420346664316732161746479321655488243063563849422490764594567852657224946095729438310587457443897999915599882141893919276399665266297404486779129396312810332374040)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2535602251470738818253036755981,20446580471487025339349932645555216,231609911204879429537119591848198055860370842553486293407654288459993847864341,6179599763702230784296741909873009286254522889719492942882,10385831787687244820025515302493221,29856974723800044570495393638947878,374784271350003903954623531,1254941489770677014982915963251920222294447928535259648227600732838244088465505737264905460785,5500250414264402898113652448395799613017758068276556510570426533846066,308312833789489383155113011,579274657343784501690655370805927760746330578144090486994442525750,26861197685253102410812,615299647443525319996192575471843457670207,3763488853161210035821440048192,3763492480381408787072150281284,22717170333583424789534391629159493,85080734054256347578266549795394034767,36601078556171745664081,231608916935486825442058366976570883722434646805258500610478022114047974874198,475120244689819433395428439,304671740017590956570483800,15543011307810771620078177014682396834822811695758836268799249414816052676921763208281,10304662541230549940045854631140484,1897361961975546698736104426392013060025366583848735879623813936773268082562866401,421298987246642542000808357192556798948094650436094013099526233319,154185746298341669839788575102529118245180716596572418778729125810894072271225648606649614,1897362868810382400923824875093090342918056840195873568297477507042123121333017872,85080896402679373814301015759250824468,18421450109367996951436727599666511014476193046,70525884641252575978917860061091008819107863436581,28272572868101218082443993680837494095701228139942815755439686800408223120,1677077012950423894793042243741994214923708,573444107519266988273413314281816626703741769218007145181657974131425736850767183730174387553351486053842,3451261557469807849598116202491237932090387260855389717980740494204404,304677791720838142176861686,10280480698129836656156081621702539473363229942624679080979335151023525665015743889717587753213439]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1283101010743089267459104409921455689046481011946688953933708206225203565702975092051918494270562301793226411581979343952724733596779734353377973836100517068377852657687663833229880497677160771620084279765970264772144944990522456291661993520684362343159356766763903216966855769879147139801398015218054355355721469122108721089433833999176378022002889823405436220928837326263779156815196120882307582022103309709243344716000198151437110067735863263192863160067885325324646054486871409691733972791742964467934307278630156776690825891629879757285848670046307521562097401370800837847360906806884265062058201551769850201240745319827986782994665184496309128008242221272905120393899570865641477450573069524378519556651561607661200304817175581139765034322516247936956167738862957704471543598352805467005419983406544253651858842693075079400721473511278629644074781587714017430991733530305023422827396970839038721419280407956691086469323228127268014951781727074888264947170353622983265976113444091032134546976240054969060090120333222950462684694439386249437657591738326474787140517841638769574333014939601892943834842669110273474280791811132375961834051363806162249762764556139722111949410203288426953938432910942279250982218163066039527177835238100282867404378638431192453745446928201756022165023052194487341239004712752950575490251811455335316013575985963409194367576613580708659420901394510894956580493414282633873419489768428749720646026391813793783419827660735652482449682745223883600544900065182369612012470394448917472661643827387381508396820284058594076659951694674187331412581769173182945155769391233761930662762687191816351075230393103374146054015981456128302556858563632863178780183802199908207196581518805830710707330760356093269470413971656142238283188965299357694698691513252680036607061951443754032738636749092646237062630330886478787138388703141297840276651574419866211113829868790167667938264769478824834340296339881452457517613359584607217195886996586692239302568138188476222720526096465117246632350349356462373401248166156882369216792141995885603950033422138979989251852746778158813153157027487147959547035864553277047748770504103096979811233271527398524296176604467036348053280266442394196187380268270909334255481136185629023852730005254054201810623127833880458453996929865451308777876765014427958518285575912805688597068936788315087366060663148829501840556431929737223673192532449436082442853375641939414275697968905778887468193065131252752475112285689990066667379931502526080968184418973460468395077383368785730160733494655842038250941210748601547399617514131345774734189195508744263502883081096652661323448171672019990034828233532077966249184082495817953366358079262549114978709835952978409792641462505782286423745531439842287563432388911286553475163069738956241296499412984301613544409321317659624926375598779746500770685023339122347988656101875077767553609296647529970730860891595026970779639581936616904636781568252086513552930021311724)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3644649027684030510063299108399,1897340247535494582529074342609594978040758636571406901376876462384472562438708784,301053965813072863680896564,76735950926670308411697885165700934310487121417098577856896669,51427902905631129899236840705213565035234078049043225563274957,10385831793732464303987615941828302,75109576449610175839352366977792909007,30830530399284500387288126004829907,10304702135968403554446448228343511,10385851600766894692003453246676697,85080734143368687593267697174912048859,30992789678531565876379096182628060,2069065681615584916483955621628003618823903,4107749086650343137,270831410996936424983109346,309521760167611957566512867,275662536672268804435386084,275657519067782373536702184,1897362868479098581214391558879490718346050933769750265476084243506144821654757097,28272990839432255918234291642308181886861960728028197973167644494980357871,25317301342064067450001767047636593349453739762320640236306066512278032575406945804016,252573441568002940736182464284453674737,15543233672049331518499060121913385501648628240965175340626958650315387791263698689782,3783299521305122723869572931321,30992789678531565876407682948898554,25560134953592283583866699785989533212784040851342349065970804848383512753639763681031,231608916935485178531381145338086172043206176239164840857391308107926250594056,1897340247535494582529074342612597269875875056655421899029508772505224459292188438,291385805829104797376519960,231610794790196187528168640545308077425348314392746853885914271897203011133209,1897349297216123391295347501189093245326752735987908168694134273312667394947063579,23131798838310122245217372402460134579481032302527174664406039336209882397133253058332,28272572868101218082443987468072731344042346814825353333831483425126817583,3451282953449089046941104512029943334150232073541202704663148187524919,18599518476948155170718102204747026318945591102,1531978382552167122714982838109956655305563128985132002892762478194913365795477565654096289605,1125519959678431445953234826497633251140116385191567176,421296576839576153515395044249418287204189657910779934289821605771,1532004245303359058970426635494458612611852005892762796575529237401120952319493633502930476943,374793864665728548914569105,2282725271962912329367962637636594125775761046230239293031213181950818968584527763,28272572868101218180529697165257776094024425721330729130532620755836772247,85080896402656396549126187409244200858,459410260377588336681721755,16994202416662037070378441630217015878093447068,135416073298304024536227742,16530282385046878003103,34156726653449684099918129865203617,373576821215871976015077282,2248733440337309546491374829143192973844390,3451261557469807849598116202491237932090387259646168444216157305479141,206044457409234731477950880714941276134,206045106664249728868890389404130746343,206050461220354868731374288618900463592,15543100264179144297208082158486884315414527103932615483916462584349160024225052631026,14040624698122540839719282743510883035156384352774305874910314194747172275557272960666602490442764004504320718065595031346354990375346925362025962787197417233824624988841036730937047719935]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 203311757791778958098370159818595579504194122428095661753019794719316853922450006217605484308096269302990400983770831546070697746902349173052378544349843836836540514382471538695936597412037147384043824776561267781716439010354370193000915086589931904757128593583790385950913228913814470483225938841282172226739111337349231236702049169617400261770490518203984270619725084058685229842228318422860644008000299741748208704803233000153462335466293045600502336333109936191177484389401411738835220986687016868984415310780425273810020541645123695320665256458139555430720763832495171516202933555399507224965115573111789593721637636408906710215088929161280853675075424385431971569777763514990658532198281852056433654944183186304708399991885758078551447562996244887902140054748376478244333230162574299859884131811171217220877411065576314028728906553323333835990349229613627911910020673582079550725042548498641571436717945553460199166113924913240347236510345694715923276274460477807907312088840387381012722039458771191050679404872704766862227550366769001337440029203240483721657081491011643840936650456515698774273011532935459567298566276379865514678477729366668194068131743290949871202043271199006401517813641637922817055031472361679623333470861207076027629635560374632659297034941737443319022006888291576992139996755391779516403738401637366699956534880205640820172685148118589315502995218314770651660223618628705758665238423367879313786625929438676401158168308161109469700652568236846122011070576245535405898706782065604921244763416659850192970230493986528425924921315739314049753957449332149957893806169623623004294694571854005510446783558219817523098864881892813134654794349585274377986702104502473796810831888707123258141053803601528005110557623470537671901221467789046645825413944932463295992260938791323153961871527877287993760585541647587899790676591846445159172922046143631522609311101530705198397568124503462977939340497265314874065836202382110006384150343056326865665754668358736150454059641660422667363552749941182639727990435700057540910619596242332270015581098096835534937021758515462591522478313438584193344464621763433424706541482979589972962616283490145079196105607068102491595313712557933689340998632084272910509670901864262949784188657119890676617573877782942201069701087408544429582342499631702489688606970450428418575271272889418062725358328474178420213048637161961601399972463213665962166503345121468756213917458802095842710491547141286499163628469436044967383767865598595040505373539425310699240877412460244460865271608926376508477657014039107346539091834797428110911473187940489238119003070116916675829102400838498577384324598151828343331891601677505735593452610384433031492910607091540040948219658414346788854901130921420744658451952882569153274047198922923389043923779394220950343063342619980975626902761234094501401832415018463808084360534534642550244956705202302554410327896372435679313601802295171235699465624887361119059113020588592177697706383271854128728807127042673790226386801680084)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [70000334499586734455150847889561997584206678259333152486889875234413740647700395553416586856305172554,4463147870441187278862488519791561053004689801119448080542,1897362868478936757352679756319615845263724599632463406659895762758269835485814947,51427804789987323427172246612477818262230182850287466894500056,231611678281139963125412887042644949908132062261052562475960051731613866696924,231612340970125470067287530007071261817877038429361080894090223056118097027293,1897362868479098581215396066796653164247816796212330532937289185676040751740264671,12550178777525117411085734997970604954516291632272781231196294714246745806311848027086189280501985,209388625539827987119036004646826256079125401018836389222391916015141920626846724450885859,3090490886482430108642793829057201336603239717080156268938807850173684480741679333,3451292827079132802518834384353094632446023998498855536654091042070758,51427804789987323427172246612477818262230182634114684780716264,309522645665370691153436905,372356974671531139325010154,372358007833314454061359339,421300394028652888210545635792285584075001019455040258321603797228,153551437575069246501986541,461828407164722774384025838,374784861591768865961189615,301054999191141123334381808,454574852247034997724979441,28272802101705236600552824863284564317518939710095496352760834825481265394,1267801733813949064304158613747,2812717047605735539791866274036,1257864354426267012416873898229,1267796893239991584389442707702,3070237586602492414321707229431,2931567749430542673512624136440,28272909956301245547939690804159896159371681257189652461831848046596366585,1257893374253856096694876152058,15416433952269241792575318232867068,10385851615280202633383372511420669,10385831787685473950608843332296958,10142046668760217489257345684218111,28272572868101218082443987468027863037039722632937584088549809408631251200,231610794790196187528168640545307676011934740841530306242985364226695903486209,10142165514631209120506389058953474,33507134947786305012361049418703107,8276074915343749669611879468179716,231611678213728576720186243770792252204173332393687066981282906101775965528325,28272572868101218082443987468027993714775082225485500350534952826981097734,85080409446521439331226377345578443015,71786750255154611560057517348058439944,2248712171553710565360928662068665895330057,8609116776830740130399568658452653408954065162,18421373885451976025779508284618478049950408971,1897340247535494582529074342612597269875831505829936067966240081416887663219089676,18821502233684285869114816296695449004538661693917531426772692439106411345916088590605,153191099825522096555531733795400417760552725651276812527783292582793467830261930818412814,421299188408250972741156807626401018496329244944744281175753662736,26861305925578472136977,3451256620956650816456899806361284180643051926243376926775039855862035,28272707718851020802488140779571134527426091526259619778493978891363721493,1238057313207405113260661678358,10304583244158525925768669290602776,10304702135972683325216325318254874,28272572868101218082443987468027993709456304260662300905240721440083583260,528174731979813524756362019354216109383966,380875691079978400228421386867605600042607758404807976906961184951214874501408,34015257238789086481451431477615149703259783147355109937873417587673735458,231612340956637270416398928324690515972933958511279169428569762547947489108261,15543218857899798264217039331372446501560110306177208370338004538453827039882506051892,337597330832048561228486412655002665918775,139587233524107021248928040063355519183711330738488,1897362868810382405861343128533656876847395451511162653921730859812236506277257529,4090307441384135574875212063049,3070244839714706269722157195673,6081606857168860414405452582153545960935477517935122358688,421298987246642542000808357192556798948093441214153715771486675418,28272707718848208391182492522445105287332713411499652686530536176547176925,1677063048510758148277950599087078035595744,1682503581780867943288319482376730669982179,252571494337836328109992096744411668965,682521272751950362207407914882661174993892215282901489,82962835800277562152710964060603933485728163410415144047878649,30830500685095894941928243243950586,206048514109032914629238727530543096315,204719610710948815764417724282999972348,924954432620267399708411885325104912895487573744820735]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 2726710149370041537708920166499388118230822393166471630796180111143110293502193722079399520430024791846116095521620161778210227011108489709754319231916578324797524452028720562616088751576554098784811499695742884702123548135448702768772293648467322820575376031082854870152902985581091651243694963592903131255320775730630683082198073113062782554802857189259804161557033662348373071250007870752739690114346633787255044784519681129309983687455044829436832586132723785315798779675946374544669607610679113957294147647157028677592125806872088144485501130534812858603046195024698940863082084285726885060448996097751131162659829689841562556256165998061026346818107372083102641615416641069299112090001835575341611703338280200593275302821881315365176198498257140494432203991823769785401461230286806843285769810059301284412884330370752321453135066965094221022620494204012464468382647684321628583449337308184377686470319901978154843255823968036741305539755268239908922098672543229902021437894373989135973321499730774265610081854079780276196081364267037643480346268409688275248678402696193372170619143104058603611451303142985806500243741041476599784807767515973529907665497914055955072526646930795187192932975756052743195543458893222436072498311428450204809337134221868900724563264581375155634255895459827359483682238954854863604368702497207598454148012157007341008705809841753033243559620202462437369108184915955403279199102614624242577202764867189171446517295144238969355873953700546703869868863514936551543836755263766200935801699341856466747075917252929488441953648325058872111984337952085454791476930356213997513401176672854433088764252778715570893662463886069953304601113923565175673859578255826410570345105429109797135835444867907547612997039657887190396805908337265704875037452582156826192435280456496793288057976971392955103061404967155088679788130831383214961922383383218011976370761448678095769920502771280182501112489976876809077503454218218534125625330611819009752879891947845894302873325723979855274258573020453028028330315228636875018001478570093253695070342377368514685274505454690440160894067829185869076128837041845463186702989928315275719323058509429934638498323603706678446077251010047955656204242411726827889340132443339106984073017811111254931082885463140137841944434288878333022990505290028928226528236574288541181755535602783535321938840911441796513919436499037630072726453635985697465382670445939036225599860547839989647116302537276011293845436023960280171258232874065815666703454409201986385934148243006187717158428778775988391601978071812548064147046675081328111879572231970003545815231749179343397757958563820737425978485497665445885532886048748161475326594758416824834178656823042683626654266008613578301480605230059573320096325671743282970994807450802129337087309827231068830427317664112303851797826286583859001667948784739765933495610704223075000684818495187901773893017836190053379323512925963596813032050296040517768421402296820055541989692078976828230671686881803414258501388709735946706170717133136080817355777673225742653598394879290807045585129509640170203627001835747006410785376)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [20771534801804521236864648308859428,28272788598688209843098880810420022579071750855700079700595545287334732326,84414172420100960024646239719670456882,35421784130496558441011,37192960029470453768784,290169057491019040269476433,28883300218163141336404689796866739,249914985616113681610271520594278523572,286550102550648480237822649,29856974723800044444341829394277050,299846662153944840078631612,36602375751213969744573,1267801731894731082500184089279,24990305696621218555133079032079063,25070296340731054747410672606913403,299840463885652536126120828,6277772272711694264134328609303080458445045757194917553030,1897340247535494582529074342609598998419358949259063177757084351720847403861091207,290169647750767599964365717,421298987246642542000986774047834219233187191614369056100723893142,3451287888154882133020780090257860373228271555635358907324548483294103,1043088755285667969029110995109190888016757257568875635790593771309727639772188229198049747879,15543218850660583817948590251446060301549995897582596835859365440335421990845226591166,150908519208819711189164955303540000942797108945857,204912716619689996034930463951455574059275797939742019970431207495665683484979748550517706,127330170322957515198322382335471978863803344670536069227746282762120677014535484656362457,231612340956637270416129179182329270353038376270459334094212050494765161948123,2193796950521053740401597882022770407839817607518021137330507998251827707184587749,127330048698624279031499367975463408110872317399599813853830315410488198866385729909203967]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 141856548866391174153382325062443689512054526428542995477412655608644694242285514091863360778037917843522804957419988916908019574542998960655728149506732186238415875593983301435289721385836210845927960120405770388786714709140955448759124873891325668273351989959235012981333108477362352273392456556648111592316613799480988107492529989276081002648688087697386357564401572901226951709001619228217124876506534675745024296824693568475810115876303119937546233200510392953437008417220424844902738581226221330447929149050839535192945966918869384464963211998726373236498624620524943717823108511596306311659809807092842965939553725762733951999641334157214396446657391165254821190142053046032115871063855075069811826843414932494400699122491726577622665123452253324556555262220607179114021441453879504852004549535197423987067383259983333445469160837565335818807398849333178564523094134650427020331086416079314229422883122311933889767685065635121885899148270220685011948303810621892469865050912907460517413139741029177540947775982922486319928375172341379072848448973753431437801579192968022017564833716492047595478939129881321623273057462727578013956155600825558630743174497653819596040399283456235986717941126476824900645516078464187724877450559001794446149721947072564761596645854599325003279204558769278906236614112056759545223295631172196104701707629006031502745243588023214147009700830105522050619074123557893506506882116868065027118798898459721890075404059838607150565407158103654239215218994749931710643949126707131733542768514661856477267508759002968712126915130712125335437260691351171629296506517824494542299448052870263453239880740239961764641977543331240040731141380196615600191790104002628107215212703958689272003609533566408933130737998659586939978597898955156484270367141770478498558394786672854332483996688385582758121001561152788394048353227241501794479225819830960870068532384195986116993155059476755832890096374675941196660047856209854531514172408727999855054260375555445308969330450863977587986676379458326217209518510045461804877118067186476105658615274676144542888725900201920781265017891755275469774028197531949400692631259361729553212301359397465864110470600114984663985962602162800581381489167362263655594197715596503796869433924997527856005607340463238123233425368888079511632352053703808749164881551107366368218276053783891449711995285069071983991331410933679771545231006772859053279498874640414453800796822800314774027925168712695720129050090946093365064721167844146911289335972699597767149448859516049411686758617404776360826021850639118556487746632964975912312154259661352919849119212186508647967784562121976498774687252725098807903322555381788462839516423341102665155657631669686838030510317476972123959443769155273943700091958716881870776735647369469608565200182864830822277401146700055644940715681896404025659593324630538348387376748381083987972792462636795571705721046875165271868423407743056310653012890257281)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [64474454409112587928980013229250323704,2248670961509864946656350574660313175958779,3070293205454354057680053282068,11240817014550000048633212378307928156238292245,51428123564036927114456620071817280550833741421327236855670050,10705599161022366898085014166655561623003243858,36601618988127030125912,299849024291916392299144539,6277772272711694264134328609392215772330732634772813555039,22717259503954093552173531802117473,28272990841076555272043256625400138023614401936299541173903162891838596450,1285060426521840917223159052494453521687912,25477083517433762505272308899685737,303474179122051077823407466,28272572868101218082443987468027993714774595457573041167670944758614861164,51427829309925112335709550124022160882940354750498498411406701,1101550599175946048341196533011340173444645951165179246,26860891440478441219439,220050178064550389114774896,220049882916645209225078129,13381438117084025949469892132127954928256591220,10142205174656370341023099225154975,180784176036588914836150370941794526625,22068380863840977474162800867190180,147561995675193791893482961208871527847,2535592580064073812629558961577,336095397918854265183118763,36602375751213969745324,1633520199447706013517081619089621057971630,70455412472758985807693058785398695345,309521760131525973862294963,3451282953047280958120135552783027211137672281596309508640668543526324,2169100672333249103243466745269,3367348036162021218834153350582,224887061952652819706455479,290169057184620314652616120,421296777706831685889179486991356759860052683502741717983618311635,3367308141019678094922330580436,2003742102289756029903573098613938696005077,3451282953047354517906097115448228411794975496437123208118533356430809,1897367389730012783956395376035166460843537585978100458959831386520105182133396955,421300192450175736609202644323319333709610113359701798996803495392,1897367389729729699579675583452678492403137656065393248004514237928100007368369635,1633476332651858685976152712022926629447140,1633476332651858685976300285975516305860069,210374344090879685070071270,275656339322847180016231911,299840464047936073667126760,24340010752750362258767647353644522,81756933848534357692519516704634185198,28272990839433862856278550632583751074202679534067543414605001006815028719,13381438117084026355517852385577411333946516976,1897367391496994648468115458817437297241765026281225562387512437488565434675275253,70000501369493873455448649163320447276361357842826804511649973956176004343253208142935343936931014143]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 39032692799229742496743319470886314373148895625736005994350835918075293312189190975744317437042435931150742108490029192696336795139360062780343019909528280044349787233910769787191105672807296224470746697806015311911888143194993239184311517504371771601726640533863097286298399344743559769426177615961412215430430411142229360387536057636775209525878465564852376361127585772486168105479370980547992189348893870506214539474643605600749275120874247541554780003495838584540615038075151284885370706833101064993262203970579977898710785604734808906273544000759140137169450155542187064603327363321602213757202285220630372580556032731997342379808925600690937463138539916097028792569186834127104430903228315345104832588553307414834938912478273198267053875063720865704320015166294182823163875098600783251635296330218881349513493597616773355477016491563195298617272892760632582820630826691453861884331148266757390920956640218289679173399628503439384682588539270906086924699636523462168616379657915551515302677777310051909706759484946783191314687544078164447230870841120051346859387588237813810704520470279355092675797187973444106121300401805520602017981422316544974062617086001596213909266561972928228437963383260072585820697790606115920486419864149102434744144192666566664160063467698350865683339326820281667938684889035727027530549134702259865921180542930244842118244130506084836327987057811736271870079255987885542255517623835862835223929807071391558718741813747542755422790393485671490643839339318925065437557266365629216901820083873778668853758494840555044033303081009568838118674588782948068479866259431682709882221226000653699972146333061877250386510944225013052570330082509854402649671154209813287859109066562360256266936730896495611804159859869388589173654236928953136306625604846636845970534042651972916435021156443493841307477292173609325058042412631755742171489837484436669478904368175545265487503694112125402815883543595928417598166665918841373777206078066756989248181119985625126451193181047645518720069193956695314300633213154244316278853659523193047882669907718518253671574369974411269947320614175449358415128149602000085894142846456501896623245737252051805360057670912903591347272551461750065267889441489295166012995170319828469703312495567607052087826882856518874959612867251580314580471796365206292475228086332270036744593100922937811878333871132565106684858242265771434364436615563847827815848958005640025368774445814951124483508540174019527271411552206793923501030759004017708417755423421007410054238350083210690266794926486883490906548721333387152543659410165664107031380747085336457524669336040300545325304245072921748229314776830630509605868183137250067015237511495353290881206633080037182659469938168449565905734407500483814175564445977880263152992362155844788855447779695704021784901277420933341347796863582758277845767258465497818469970776101510026318228143519667061073479230781668941963582558228831964660668979098152760894895495622988924160589742632324785233369339256783536632856078952631902173)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [275661947133071982442358275,2466199027173480712359175759466,15416473547005324375427447540622963,2535609513438434789498658203252,270826244305052601908143733,1897340247535494582529074342609590593535960982726595377617475686174678142305838753,229723357652880235920860834,1238062155109366094078000539300,275657519914494292149970598,183777976041308259002787495,2535592580064181918811824891560,15543011307810771620078177014657814037116838637053399873664928260829438622304976381611,25070019022813980751505098938033836,1499385806930815345334687707095406604728715686520603139007671391813876667055811056265578358448,85080896402679372190807408674972673717,3783299521305122776650426033896,24339961177118580614634365438306025,304685908162022014688339693,151546758837037952868362649942642566894,23041778061239888141703923252995824,3109852876342722333381017642739,421294165672380001581370676481338330059983456507504877080274282228,15543011307810771620078177014657823020602563129558700989355286682967422286815933114101,204721233600895253465997573148742952694,6277823167679515710239369540876522153634099609597895419643,6277772272711694264134328203654888385410412299151247058685,28041933645486076700415,4129919095638926508367939774210,19554233678300153738670968645363460,180782877922809766273437100696511194885,77104392404992857814493172601720219398,3070293210325411388047329142535,3060848111637677164261270334116617543513810665681608912417323809721635933747324682,25475964284228668315058909844973323,1688005245907568336105672261064098286020375,277149067753019218712570960580185466651,301058836564314606005331740,276876482852898320895092509,231611126047060886808079797618921916395882912693962696928281619415630886119201,1897362868810288032881360098683591153371428782411532720653701927219119995715757860,24340010715273661994849125444527910,25317301342064067450001767047636590351181034420811026421955946090333653073069579904819,18700085427920177802182349927813314015961219109153216986065462484516793836130325964600,75109576449606548619117630926098933564,12683466099612409949430828266432360281519550332069518843036948019507919857130668145318802879620926,206699983976418677448669186385327204159,14006555826428095419675884380261923514299492160,102809328925633356343551094045055098226796718058132383463048244978199118668354704594048371492303087426,10304048454061554695533109202691909,10127113704334950619196780080748165732237146098005663557448,205410039648549693981792946664062856629302569980258222469374362504209064226888814342973260,10421538441719040612388050029858603770456521618486660835197,37192960000856573323221,28272950384700303009187594789645177940846208866793003657670535928502724606,51428197108845785094741765750595701192174850584933540274546687]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 149762103105524283616642765977684472705910477621203337821083784606755072872376258381463290193824213021807349249219907981193996424544715091840577545052439840281725922485672964836098682503729169408579854885342912533029765411460343752925428490520379747211590947963409418393443546981316757240069039553581708972461316836767455215739624290304292618134231180580897633285445541023042860294586461902499510017709289408604251228130315934776525656386716165135063773061274755921719429615765079816732360726188975868553761292327535212789909033636964100974449284613197478416496401801897664390033300639692563065169613168238272997811805219041908773758588788370655345332079670845394730252941808448938597265975902726980277585426639839389170439064553013300578424881804299606899673758341378488945298109559518708355533897009624886384077058052751163796167022540856180255197177357042625793094741165302564058550922295073932852214087745311297892951285159082053736261341021152203925907403304213265397800258098811890377493428887864957381510299097772841680779466454960249153468614020813305284925760213065999564909672080764305727802215348617431348379169776654401367318986857799383853507977846282613816733815370173360223525908371325882023134435502713380126847486640110445870583452488440954788873474094813801535968755224541129735444017510607323456418334110063071589867070717415545977739717875673080541291383147413066528466261976134595465398287757130179713073790419463444906759438986676082014060326559291967572990102041341844029010681938696023667078325940170931474189791594255339455078860077386688830169545388087564749865887836054985376670564050161590813920755060356396937068204474831372133143325867858183199756727815212033457753431728325309168620714040624074977530118737821532967087713545417123778214241476456554260978953568970883564240292273452443551517089132621303363598374417657633075233459363604626841015620377852479110723335983980525863654677680203476270872217706938294451369357232258666113388174868493754244203055807851336386915488606506384387652586466800005727277100392575176011125303737887896389564252836505591001183695949260050317581718540103246835091852894426120261244457520550437596364157981607971915004518210051993024976917227964069906524372993730488872260530546194959487563562876099239111232549295518449411190139518876742838549580401804174847669130682129393585881756950051163455157464769291206113230311259844211565727906384661843822714403217706787264684756800323959841998435018497098882996478707032640307454182526770286621337880113090411276222876671570510670140145766180104885381772508706168942999587375936320474007524625367352784609669830520302205367753098189873757663309739704836317678971867593439594873590478832457852042834950238295418380670198567485095306128709683815611804923340384552348549699460310160018325589540351341143857396698987826098835616199433239366932841749562656408135982818064490739049117886740498353021064597834597651708684571541564805616778479005665905966334553507972939959309576221759612813261099144580666256661943034594819791836171074008231715350758553064908300844794152)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [10385831787681637027841510403778561,28272990826265808464119967127153821097578373698944952786244997378091165710,3723878398533872699523302991887,28272572868101218180529697165257776110639775619056875534220770619910170922,2535602258554342583554009770284,67967944554569775740552223183770609231596275149104,421299790715664671495946128170279899539963844999740871071855716658,1897355630921368056299085137307978732801026873189691555190369181329086175710718262,231610794682348167109134346238584093197243157983164577314493106554135221545315,11419359164860016232612057489287839560109599092,270826244377184972400437647,309522350373323932762286481,1043073833159824515158757272744973869459545500918301281535911980712963582398208226952221731227,38483164257208261915453974958872891293112834218818072919160366206378272412610976255104754258330070715958895225343]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 28126446128275581158955902998045021332306723632912155516505144591151956662940340994759186819233737719532735362798882247075399875624308562151122011399662124351986293077558263248424287587284066813621719250004064108873742489372534780738226791871018562934095276174517235144742043227315419419317101593167692646844646198894536051944539411069958533549450987413528910388007522383719881633301307337768777599289694692402139436965361319990917900033297823099390563620340746605886251985988269607200484231611650803992659860799441836121184338204609717492737388006980926227508000623644304330266102886601372181378461614042844960914657906311202087280945461409130047870979762912206933579014371107990289494652855436789006393910477411289860457216132667967945148376405191186805906166572049542978903313244465972344793431597436175158565291905311671418058819427139394377249447449029787371220191390575449712794766077591641645528520609276428981565147793542875723231765824064218610199400437974955161239464500497097906003633596881778874467499454736150395400963919981856320585092494848239640567812930612894808294091895204249292217153491677652472948217379072678271808822578224631168626236838337313840305057340358325120671937056461474186793062199225507753203274058328203328673882447079573326771176650413514081747222614100901172975509644873498919471326182277965592453622204902698479715724188983324638378281859251722533235688309882372154771793919767487899843211401103167882397118370223152550396785806800522891545838637063217334435252455920109387132984185066588715656403290553437425944429999298877537209221039430184170068058217286765372456605605334694882999890235342362844079133922067797313343214943071232598476791687822352118823076664439155594004367427697246081096816366703913474077883181759461336590445586115117124445389280299971394233720237938665921830859626177720658519581650355794725537405180002754977082125423075818347060258813797522164750864082500257242528128651196687339604554548343676396644113241640591964659800530061486727995345468434578799389955389668681733121780501243350829734079049899365950324940507071598890440261945208918996460491293456439422897371874360177514851037554468990688848147180563017825431540380838922114265176939306432921223538166616477094419655976808867492311346785708056582899663104285273997973458531827635084860816663252700360622716334059873890644298050388336211883163626560902918681142872151090885130615004978601780305826338014702648632453594187914868347853057226122684824973323811916965385249866397912005345338608629280258558821878466811800785540222494876294142317949406816909659780795725824628887960264156720075544972642822507305372325310164917578111871374066356893014296287322188592885174475333989204722273859164567839638089442387311844269699931875584606309802702368900465509773253781466438945700319785140984508316864788000128933110581142516178936)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [23041728506160583048569716004268639,898017131905344045418068677624732046513154494282476192,421294165672380003042961614802333466765388425886658740552524016489,10385851610442729025953329240058731,51427510458054199411788416644340845684724499041317451029457773,10385792179644418643874712011058030,19064335845212502002979749035048388867868159618506122421350536315091963798071795657586,167502525319324692124102191981284436853,11749085873265612647317690546732965473049827238336674411525850646292634499038370442316925436210095,19797890041791246993900453969013680,231608916935485178531381145338086350481850160102656510073659023586102548016051,1897340247535494582529074342609590593535960978738424612432240427373082227433941940,36454045257665012640693,3723877190198438969443599297463,274495966981184685871136544758338825144,85080896402675740247755807804422826938,4103816290599479792122311665905450514641464254,680604615468953804501072456292040583097280,31584104822205691112385,10304702155317857622291826936687554,34092609801453159197635,5709682305021128763554418481198096366590897094,231612230407357858803632911865440331878082925708192890684942822429573958773704,309522350283232149005577161,4192877697313369798442044583406053809145457614,85080896432393559910628975008767978449,500954137036049502311660617508715479313364,2075225848049641707168923432548930862730836666337553098381987437272865440197815255,22717259485820206257954094181526488,1897340249744107344915327665582282913801028643632582164576437778879205945518238719]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 17328829656374566682966764327998082474219757303448093565935337981235891025380155298967840704381759881346872564016443910939817832095094771304501019926054039679618312133009356966038107568097206119209781932829825728748627890940382147063643170978833653192050942717163021990319728118226870911764986761706689924553907040003487940962558675840279603157797332992554273482503306819008378319334754652238018372652779947520910127766179543847533911478188629112973989875047708664395656974439839584445357483865481245453685639562546163849854102035464055714539816626350365596922193512188917429607705161666813840262982698649042545440568974037300676091193997055430984216554405636164513972603217551441502172864732832075361050425611769751250739038037197169962278091907064902338987662604460908859018912204736527094926388526724982666961933671576676611267926311349660380999979628715874309906658457053691898746170986378444876821951112981053274734594920650932377298908627774487622539991486398128722880457879691984502190671642498271511103117413994277784122894457851057095733930598341381388901311160035782554206871060711116311874089344660197674844202815234542237951240372291803367298599882026445447205698137879415590520523951730381058352134293074804165920548522446843603906355003537663341006775723434855305817431060069428563983138024250999167449999688062970641950359952238141327035923714187328859973012734756236262753343123945864466017768304804558643959378813019930155238741067828247742014605590538074552106375003504716331164170634215493891965699341935169535430503740309911609966788247339206505780231121449691716167107229417999316097305361441579495569345609060926567520581996127827912462464905727970203837348026751579936494469387144390033240468082331574419337976865961349265127002636653753230587469854071601731682004088736101419496764792606156163431330310193313342776577984994083331812008440947650235808562130301871093467859666169084718139825030182238284353338172988389170081828599778123094477793481076227562487886479545294132614342469110555954511045965713084158854266163744663686386441291844512107389355072401077012701663502132987805564864694305322916290581811815821606550634530759581774225577576215810529072811300934907369639219382281510772753579921054249738730836676176022035259953513026670424178370734177235337625442790177960384520404818920815287322654005671505314316734343034801236382488470772785359508097420211094705908730247398582149284859519080914162392367860639250459518233427753305317820900310700041963336532738073660700124038628012158748430177871619694977932438158640183359095761669946151930553094713153502085835848391085285318297149381740010184194048346507835925517802820195073517787521523302868989270173196459436443310484842633141388081694262961313043219404692083362773183241506670570956689557696629717615433894281305319597219242284875425888603936714120464401105515209189023375029377371990072769809103579371793852013)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [421299992196062104461672283389086692378604104888986167904962522150,22717259503954093588206726867987497,1257898209957062497617536920618,28272990839433260254571817714421724618795472718567609391968619377067994158,3023906820202296645456667369352590660163756578898123814115260853364350966073044016,3070159005391055660314035694641,33832327020622881016240913838124082,3060313513663579979918120070601,6277772272711694264134328528262573726665614384714757352933,25070019017977687357384608017165799,528176726389724575761953505603520090123753,231612009335734297469142018180468658090415815171894301851585039332130750082539,18422353867429172723648597384252500375158009324,696982703574049205384822085774369082191346,64472426158248702742460201314458152445,1238086333625290016693999676927]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 338784155643711746520858833217617024653455888495438614627766740359617027735087282116572110265558369559677645065674813490331810654137321180526975092343337332087971609889882298301584048378064549263621456754366613454508500083602042529022377533498667570715896515363904946765609214363093394396305544316557018839362432896159456477968676820709080381197129392061616793231963679401726070628282186338950257246906096643665336672021769161815919381563843868836864255597007751422303780268844630980538628742167656140108717448200717598719199244696588331888035245033962272164351562620993571293469667412137504808995342141296575451029278618526489688477236160097933298094779204533095815526795727620503159213394216978355098007833699051099014878956425293939233621371889061616787735406488019564207639504710134251038012279742645837607127699170666040846300552237555520931264490566135662386355117194819840598705236334283456340517800386039281383012501070122634140085455149268282656364645134589104663968853060887743322223276848305628193600840473436791393056259772918488123029903821143745952947798690452666086707666517327784744229733988316235631918065939895663581078700701518431905877855585233004163689813156104798576742655858826751816614475634956182148351313534327476330478898340887027560659000927146340244468852640102099004201662409860596968447138884099445206003414782986910926077770429194522085579496165657138558560337067482663213000291663075754562802463643446858809634238783092805291328448030069333087338055923261990326338681958034348712198486313539176304818370922101609655402952674862296091152440303583533938190477781822783971909552640517844768279771608601620689036543055876410760391362371954613686284660074512852316088491876069301896393081256493900788951969327349771684699935797873002066039688980825595609423051581500146697484209154898265727924745360358601533071398513499931266523616645064348659043435905980598153238722180338762121843719634561137157990112458653804352828431594769221850453151476048732355640669836718286857126096307341983168248786860928562553409670057781642516320456062331982935162928958516902387550073503582281072872822397694018817796344491023312990745252402685065787841095041535227581373044730351606006188241365288503926843212577793426746779866987398018722166252945650338741579683909847254538431719512622590175516675773044590279355677061417138225763993209310280258233355093765908261370030817284255883785680087397039248218275308648302539234379369808293148395467081015149119988333283280457107797206792533043487842368082763364821021708783745304823870618377009578596003745429962666953356118756265621555266185519378384026120310877962282116798195185657481193083011344512473101804922976039323674128548857542312374122437554232852940438583180045340044359667266834843959674061772754414619222153264952563582123403655679539899138504)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [34156647478486546852604745595629056,1257893376615039338133457251842,17243261658828940412797231308280873119075855930343069476358111320274372283073233989131,3050435389646198234879079263756,6277859085543754754509487314753848292068405784816236015142,295010370147117773814410797,25232575411297546599930603275497010,10304702135973716342882254030089782,6277772272711694264134328203654888389248596074378497535544,6277772272711694264134328203654888385410340221765999832633,10385831774383895787981550281207396,766329623133751741227334985794084808923099801453833846,3050387023758976494331505847980,3050430545678778431340501315247,6277859085543754754509487314753848292068405784816236015282,479174069358306724394671279733439860453044,3050406367162404157555710799556,3109852876785516261938224770758,372367009952535209028398792,10304464406750605471758573379038953,2535609513881156653866368347890,24988513007105068790437353270062854,766329623133751741227334985794084809391500554201378598,304684285785520988619190055,30107896884559181426472,217631442927400348351377193,34535655960183509004074,28272734678792665903907767930942058283965035885322784546432642442983288619,304677201370999989695065900,421297581494720654265769265371027777782237992472711114927475961645,51427927389630592698280915280564597972306126326523706448195374,421297581494738613197888787506086664661462410158456647026564050735,6277859085543754754509487314753848292068405784816236015408,6277772272711694291358247758970543036461940352628535766833,6277859085543754754509487314753848292068405784816236015410,421294165966631120606751518362018965719292551082172008845859008307,421294165966631120606751518362018965679668798418482923015689383732,6277859085543754754509487314753848292068405784816236015413,640152700308407204597694800431453443607730738022586878758156906300,659898754996261677103554430622141649667523568410189837118340214589,666480773225546501272174307352371051687454511872724156571734650686,673062791454831325440794184082600453707385455335258476025129086783,653316736766976852934934553891912247647592624947655517664945778496,3451269787604628982142980431288655828943042385194552121594063105208129,1897340247535494582529074636935549464991663319808146579362193640814526267413573442,35421856179289668890435,6277772272711694291358247758970543036461940352628535766852,33647816052534278270791,25317301342064067450001767047930916301648766592623583472352001608065576093699878825800,204719610057316475021718918139340959564,6277772272711694291358247758970543036461940352628535766861,28272990826265808292468492466947368324776138261808699303698490210867130190,160191284663678515975019053803954941775,6277772272711694291358247758970543036461940352628535766864,79750578218625104118034003160633819292919021600055605183819601,229723357652880225985802070,309521760167550375250669399,2816342263238830032897702405537958928096288471685219746570827885571902793061412706,3763492480381300654498920673123,27260667799517253056828850416562020,24339485793635942417332294083850086,3119760032732722245079463243624,28272572868101218082443991853826485052579854545702493460045538514832600937,231608916935485178531381181266546565550724862463220478965269172088664892780394,231608916935485178531381181266546565572514898701845017622626650637625673559915,13084477017829842435625258154474897322813774392557065579522392277661623489830453213906999234506604,46051902867591829726737645701961657872771586689167190092444241532420009838,671417286897510119398639214900043103202461963476298479452872945519,645089213980370822724159707979125495122738189626161201639295201136,653316736766976852934934553891912247647651868954329100956038246257,640152700308407204597694800431453443607789982029260462049249374066,666480773225546501272174307352371051687513755879397739862827118451,671417286897510119398639214900043103202466799769944805922315349878,651671232209655646892779584709354897142673969382341847562132041591,659898754996261677103554430622141649667587648710509746878875086712,640152700308407204597694800431453443607794818322906788518691778425,646734718537692028766314677161682845627725761785441107972086214522,377257188291312269121434793590469901293744838157717049614367372243418789883772,5500250414264402898113652448461153101434796218411523686048458605506429,10347393257868246860949798420786752262935358358746154777900443948398157296081384770109932848066430,28272572868101218082443991853826485067868816391111151683148177512040673151,646734718537692028766314677161682845627748733737503272135889432448,28272572868101218082443991853826485055238635095440064889712104588185841537,28272572868101218082443991853826485041944894596125516640549695592784342914,28272572868101218082443991853826485055238634867649426254645216973349629827,2608795795255194735680738531456987734684076851707281389495048643681671601466552197,28272572868101218082443991853826485055239608789790224287675268172482523014,20642754320145906873101811834636823932540742766876822469962500757297190150052442681224,28272572868101218082443991853826485032638919401956509182904699850053529481,231608916935485178531381181266546565675973368021507344608852349526301142331274,343786037496150556381808805736396052924463133844855499521433705778061152235407,187009079901387588222043803482630411901991015303991390991432543970486916980602827123601297,1560496886220849927922741077767439628531269113281402243296886434879023787722562641890502029203,3451241805188136972954588849344053350739343664289360926292193651371925,231608916935485178531381181266546565550734168438394826424102755716349102206870,28272572868101218082443991853826485052579854357521099345724612263694086039,28272572868101218082443991853826485052577339338730246538592042805876797336,231608916935485178531381181266546610288363436189672845740265126900323868127130,46493614633786425809133470077147387501063681366657134580361936209670221724,28272572868101218082443991853826485058561705183965367583788024142077276062,28272572868101218082443991853826485065209062107438356179546516367295524768,4152253080906870908380301694110171567752899373528436631565930081464226,231608916935485178531381181266546565605195965254585325026541458279298994450339,28272572868101218082443991853826485055236119848858573447512647516606082980,183030494010109295084800745497455845181187365740757129932777906410175045519814006825463718,231608916935485178531381181266546565485393306794910422307505406034849516629927,231608916935485178531381181266546565610637159730762811730044868699728196317096,3451241805188136972954588849344054017787626924958258422739885280374698,231608916935485178531381181266546565485393306308073170697979617606920327802796,2327189434230041748410613895915858742784886117433520634677520963844191806166282158,3023906820202296645456667369352595045917515748572422248377772423610876313541193647,28272572868101218082443991853826485041943515372450920293231349270673928112,85080896402656396549126194006313971633,231608916935485178531381181266546565675973368021537055169795198652898721312690,28272572915821653885441554352237036422827520484063953132437023596433289141,696982702843813119293798148591810379394998,3109777922941762106782305398711,4090275999424091673941211459512,28272572868101218082443991853826485067868816391108733093603130117326811065,577623527130201374995805971494274124418446019135184427242002231226,5338490734261499059345650357939035317392854504794001004547389040537532,34805288373654612761776108930772925,3109834742898240070094595469247,664272391165903886098524758687232152711104,75109576449606548619027552336482545605,256320758936283761515048902,81853548257412316267930099963358666698086383792074,84410846095022440836413639379034681296,10304048454061554695528710082244564,3451241809004712928737124929520876196510459952380007336287192957988849,117305105187242967780307016548053315420230868603813140566341746426122682927498770415821309187398479871]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 44947565849799435460796129307176020984311591913970405290359016582978093395209779150033830826233993644578964320794687042625920978379301887810351629280392895656986674832250923576643822755313566284973933097990431467611699266738138383234073534755105766373850612065473421648708737987567483273412841395165592918825833141845050206982264909919698830855526473885139404363173662625022443787133110978264407771008771180059729482590920527048838476784572325523562826420139164898394944873994516545756618318877075582497723378435123874226395092757289081845697053357050866978841266073865861853178970703929109569620988932014943431992519575415876234831651614131162160267712472536448295766113782252336648557492237337808366754293213924877362505701351385222766285306692487538049802804865444959901707108829887766022396702924517543984626160540893858658295430204218580153343793363512530162727623801429186557699347724708317494409055868024969565327416824225336838556623073299491780711890231535642859314822735950081962553022012261868544161685347659560602069678805593475420418328206036600753539123914602435209541804497229249967525579509864714888040152884592501155142108909974033457336755377102751378800079937114823303477850178690006961559137964429252057157409588779463690631489128956516286232762700737173901358695922482504730696707299939333328229197877412716788244460618601500254073370933109754845101308619272087838270031216798439780318614905593098737203618370708503332600842635652078721621960803854178191076525667596957402740620078402679586931064164073990329442808122353727391632141159942671459763772385998629026979798565737499136306903665495010958086953427883998855292101381318936722586893193290659067066772990086152480280201512739993613148548253763995666534799405923468075954781731665137626406390176078970318901696009071619717359626524361193330011662262382408563350932125241757631574142112873940011442127797443026508697204329852760406499602453458635729529771317767126447727294397546804942943308981515486507673465538641105454190800979756684518643483436107376749207427204764739403371180299314596261320109392444187485395987435088733189689026867330266592677119763264707659685146892527566158113144126521035872197028456887628197136357843256962763826605102720510107392442975780691704364826727327100319678884625355443291925178705217664831334296134155286791362332443449671415951892540245235722491805254521239080550004060842612984840838887696511977762656153285865845242974118582015553380937961117211858560342942671674057617702276824000082573644212540226702332320988538726408839111480169148840584501282931968746213146647708207353898979130372129942947160306485367506678344998396425240970777936417290773926532157093555951693102327620615457607162538930850689800432523879711310436941714343338906133426894184666181484730292128898755377511251397091754129665930095538190590318236313805833425183050248299815548376552355285386410744787348475685067550162811628101435071124749580910378384776689085903901591492781870374582811888791868848818842240836982025622884800415723266216878775955464718742116272243535088494190888727662099933523561014528687039939157699019211623542941594834468210162353810742916742224410923824405520521977612157676466087205746390776212422477056388237198128237563157894838377978917571120867175047479403008376832465321278755424971232928974877232908394201392188581514048008788531483850543143665184358266756941273767915830773320208019798042045280074178136731898797794252143262774804375414)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [3451241805188136972954588849344053347656120291670142877149357769797697,51427510514925612937467171691669169016338288074433912877527147,274490611761449387114373332245171974255,20122527442519702077200164061098098,231612340997090355457649983186995918340998160020573901359054784462007512772766,3783298311641217184497502236831,6277772272711694264134328203654888389248596074378497536160,23042055367062242984571076682068129,664272391165903889725302217531119676829858,35228436556652156134108406180030591140,3050356800613450082207563690150,109621231840365317970403822337229443215505109430439,37783417921032668590253,295012731564574978445979822,118124522977559182704044887892545577990018821649094685838280116225957710060501381448341844409553399990,577623527130201374995805971494274124418386775128510843950909763767,77103905656923706592079835640368345274,588069079395411783856680324378734598074555,4540037476810338493,6277772272711694264134328203654888389248596074378497536190,13738500533277701345584525480640814755399774401,224887061952652819706458306,5441882780582800120676116861285351378241007811,1556484484292394396643883171277237721644956860921023853194179992535702005177142496363979649225,11240936858418666293953748052032969633069510859,1259015561723345987155011115863099981724678336855621732374746416728451295727652034362358018259,143572851384055723412567124454508998896,30992789678531565426005931521192180,421299188530829650767879292433131333096998655425795869814448632210,10304702158944044785323150825927059,270826244899602522196095380,25074467730535851316136834309577985428381661374543240047531050110377010966916512887189,3783299521305050683868794794390,3451258266461306217377557378217397019661811422757424208570528490762647,297431321127621364546646425,10616428886552806591494512167110823611964240283,3070215825937757376390993588637,2535592586705766436268445053343,10304702140810157419041726221693344,167500902350179098157818234926008021413,105021344610109529284384611768929825190,167497494628030843526889906401918759337,231611678281143254536262052487713558390677154243474828348442314935107870175724,64474454409112588224182001187087495661,2608795795255194735680738531456987734684076851707281389495048200959813831631876591,51427657670423073676114121497991931213058111527717521159270896,51427657670423073676114121497991931213056045492381265689489905,51427657670423073676114121497991931221521920430593232469930482,51427657670423073676114121497991931213057521231907162453619187,51427657670423073676114121497991931213058701823527879864922612,34683500108955326231029,34683752310534458978806,34093276356190658507255,30256281531265033843192,34093528557769791255033,32322316867520503624186,36750202129710532735483,51427510458054199590205275244425472017259329331867520965980668,276876482852898336198144509,280504588657459513487667710,379611415068972046080717311]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 2255562222591642121714848615210000534168850636206905712954893296911112182239317473602538627309000383241276268305312266120111355070191434078312765026288561771620045240548352983990652066148263249973625509846766041912818801591688276406481844629537801182279420030018801875407771685125511309880667435407836003455278465856667725067145038668772347821436852005709537127561831743491191743598435369503427579778136996317141018922266497061361195888329553176574883912355889300896286505692443959843826555351364718436361376696632376167069035305037616857972973833988203080373740093748031232225680759821909539959657044486486475751746649901368207364928958820794694664117078651929821937397799176258481570135299429750322637936726264958172743647405187026692118046674094197175639303592946248016345078744151136272691064221065745353700537116106537827976939539603459191057294550400386542561351202031674043369735282529367631838518405397124099630826200278499754724622948257980073598002760262231776926681334000773373170186383802146384495128901889410343742202771204362674608730380343189721023903634713847773404163095201761327713007874336270084965952632789187826042156778613922208305878111270550412892350531033531921490224292494194613477616424498400288330156620023626103661407135482020904105286479353686395239519252716425921207451691310032935902672169493857859098137096642312775058169721791410074856679683191924947017281859056252697603289765652715254553390850202988817043142026347381910136115832275065836734153225076352398351307237633066936371632960446756375468090596114196580462595371444431417976095431597290815370294476219685395979989777774302515640111132883185427294331342713444048028293928700954699808251278728928334751799097366245580613163586516441085031642014836534491832963441579150931807839078025919547896472162741796112275719663023070931370044153278835309012038403660696630346962891204780845691094986738055261568209161027505927748880192751461780456347679198921145855626922324510687561811066573692008316262608264197929336497808275659581939963591625033691990984883113270223307019869017002390540824777510794669382222885077679656294098505102957247319626275999798256887384385197822475025438645734128100724026903830682394230301874579691529194301968254108247863607054690180994368154406774080517937486976866146628073334570817669325644155601174320496089034872444166185184805923858073388102189739309102600451853063174888650199919170859119801413278802963538615214508125013333566938750803963483199659289968530321635571799065459607993160126870766064950025238249498411466848657027848177032870500450973666999124669876327344687017328241980219659324546238854755778442523540147714548079432633768976998038806728077430889754114916772598013409594578136166235672155811447571737996405917186254537621733940658390550354535361740268071212289091896949278169048386981069303078329928579083813471980521870975011497721082162346410524129647253518483444969516568275181944209244871555712281971334138380563331360026327670985769446923690301624593386926498394264731540647178220685074677850507853710536)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [461828406966557793710748160,1257818414654825881338197094913,2971192714266678324347779592706,2812710998254018736017188762115,1897355631142210451189299367655200861907785294220296268867614076011805713099567620,10304464406750457861770589613896197,10304672444756324963756817030623752,33831673308485212695278006945755657,10304058361208646437395001294565899,33507134947786305012396238086386188,4300346259356952653089405051286029,231608916935485178531381202223019970780287000310471823174562553015345481691662,3060848111638068088424658729258281988029711620147029085081875832493211102254903823,17000250147222664865127820759514401412721692001824724526056943120617834555732921037328,25074467730535851316136834309774192752484079541379168412574557784246028843554817618449,22342589600843419810156341003107402975853160999602484197403234123330535013532727947794,149212513934243803418234752624878393195978773092375597810239192705041666238907057578095123,1677063053378625584836737272306649453736468,190490342556256094717131479219658157779695936679858671612675670498008799451423130484519445,1434214584138868731362022771817988949346902739054769825625714190221268859745894829383584887318,156867727846904408840717657774124085784,3367314185648776187850554520090,93547211562161028175344414271512174780365220524579,1259015561723345987155011115863099981724678336855621579926916483623775151227481116895488160296,9168609846400750492813478274314796,588061104027466789758089083147088388436526,39881383658228796870613430416479367727,3050430545678850488929169846833,3050356800170584100454366065203,12282968530377239308981761696687376660269358286010709735683899107117873878057707924344224226620014,2387036148129485328607315800873,109625290238385477457649492281969434623558860059438,128285918066809520946887028202214568767,421294165672380001581370709152434293261589255969114622996276753220,18821502233684285869114816296695449004538661693908225451568633209518463022504002499397,93547211562161029392378130639611159832523335938887,1802636564730466354233989182280,7870416797987819178001300456387401,3023906820202296645456667369352595045917515748572422307802524185820977779427947340,2990994923619346664105025155918,10141789177232341332106342524826457,1897340247535494582529074636935549465170107398339859382814652871412027368569353057,25069652552667210116034181551403890,1897340247535494582529074636935549465482312362008184104115290591288914619134817169,10142274488417794773575698454852551,421299188113898074374592799934495514992894681252128833517604746191,188998372847026734790665332475217695262392840085586742119887167800352824830601532560815056,3070159005391055660314035794897,14929656102436279525083733486220244,231608916935485178531381181266546565572524869047955194738445152579569834701781,231608916935485178531381181266546565675981339900570845105812360723869410964466,7009773998706415158843593240725496542003705706383039983981818828744903687854851834552572857747044670303548415]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 54576565667988363999289921206265658337123990529142864368557675880118769257133594630329940848482971308859991613838490170653272283878575730558900682853565149148393213687174725866845788446811299181855877742259164836817488324060981387779628130340587412826859555407154642760718909968325585271201466675941892806726845749792666640599734031482935513411053221930049140395379774044584783105391658166480000297775103071704070626847085448862378875637241025391011827569540121477608149622095234954928722306474044047487267431665201809139513539775895896013849857687117892763763614439618576737323688143684169792766179490927368722093813778327421933284500104164920031873291828019680827744463571053014569648843630575274298835496858702310220175141253281699450199234635265497135617974372984610929148593478326706498099651015499140447895034685907660431462531038713136099729922012817468955687750516950932985898788948556060361437117791614199721523121204280153808418488732865201243994214595598986424584740721248758013864847592782775145182556383949977142371906054956058419138552672967500087954233521464546886995254030987358576470144736987241195316618532519185456721609567412647905521023682754566680222513060839299285281501369618325632800884382422537481968715087308316866963619332069416793663990354716637617428786331206374795101308255634131061257714977339683626196009457061333086797061686512980063794122090780068632004848273376688802064563437956540499915981886749472057543331462998996120014423952950541251586855067813460376176422541230814350337423044236580183345196902102280232606548403865885417983067812643328809807950132875592405775592270287149334202795892515897631690237270025523197017974903165603767020837921415616810810494848270194402318562888550886060336704714045932578320018080247073398520627112600105632581443996656008688693604549878395953968641803332273339210991200361629442285190592192356515094971052878672703344243036314681333433785169367612096792285573201071842384474563346077410500698078984298600023268147185413292700814995326331719316334692183122147712781676591445034461863642095615489884525708979043281042936509966000119665177909591234204631458222598438566008766354445116893100670290822668082512421780978419264865112444157991545064655535774141756060988189383474072429151519985789016707884972356044270374979062595858094743231769113529558477682648121660549024321489461336276823349723662565492229100279765917203956191395262925368382018637570206530068221450657466549920670218519475504081625249885257141374222236908595339980456743201229202876337769728246000380310091061473834482507444380224393852036044773619684156753717155976758075090243301428883645181566512233513888379876043119484587263288150106435026960502097924199421613360183864312382760720195323542173935334224343400750004709332162160086941950623533042016340523978426638018472675871870789741290151295257112785661022455346269031295948813629402950808521669638044167518066201397931464605492470107115913119390085695243336472038325033783859675802478891938690789773754460592088776296100627029025312260734)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [344690663193317089158555454056776427204566807547256283361335977608624246535178,51427510458054199411788416644584234591506577551948444091724851,231608916935485178531381181266546565550734169412178302219928812339351523570741,188998372847026734790665332475217695262392840085619418533329883641047986574297084958225462,4103816290599479792122311665905450514641630263,309522645683327904588477496,205410039648549694092315251319466843072012251774814522773284131555643170625511819175703623,127328348633585841111680445855957165844323733161270838411666934718498384704803527293711464,30505942512520507678364206554199146,85080896402656397139494066352808703084,299834856075436534088905837,37193104116044649182320,33059303885329165890676,1524632498217169290331974388503337180476533,19311171596153290128352622249686136,11419337390776704127111054375274216567612388475,11419337386788614451940479583725704714811880573,224887063502045025833333887,309521759915348798266422400,309521760077478384851760257,51427657670423073676114121497991931227566549528666378343462025,270826244305052593585829002,309520579377813059704206478,206050785818193509776291195886045443216,141255342151687217143748636653122894609748220034016276571032378172090751237465907946665107,51428123617913723785255240751850064493907955690781708494222486,603951600047340671670285478415191732498110548978648121764487509144,24339961197672090489566136931366043,229721881895267356502111389,23041778044314926414897535674627230,1677075682668208464557948565369922405446820,28272909956298834380647747667294152859133417242953512678325172678693926206,51427755750139150773044348923364857664472763592176746074387775,304682366927719370751423809,3451282950235016760079218888729272064329788341235060796687666299974978,3451282953047575197263981803443832013767003986832917067001609487037767,27452034149688306283850,3451241808201513637798001318337379645012034296699011552359240659023179,2727366894634206519794475220105884152325825312681421620085189573960391048379151692,421299992245051075936613596321290857582153006483962994449944851789,421299188530856600493811362105822482743996865971963638366801409359,1897366487975806127733632946431447487423751391143025074979907079219467769963525460,1897351107571985900617902808590184702425865524569556296816306856542980263776269718,5174301065441922004403806398920305781714236831,28272572868101218082443991853960447448023397484137147354129794016792556960,231608916935485178531381181267643985494207672190051507498253921854457668973993,153191100040475641625003429925781244295356815915407580620730452215906667020735245078771118,127328591696932493650460879175843514154496411253597603791771926325362054429984630866982345,21156101180342268637331997516293083023036960906414185857148741950086158313338737550030661674265928121986959744926462065030655]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 3312050546026905287290095114589583923484122577041880134484005383261227575101609021941678985228509753181318666961730879323492420431653458356025151951216355897108479635250116445695295317786561413492856035905799680900418399476213187368799568756715766492646707629248887589920263090518847707586734976813597210990885506981197189201595511853972700662823744335677918211188709935948100748607256155837344000249805129743048371985679334365607499943755860617667867585753132448412510883156334208286550894145659758271111171625741658495236956226908752547028377365705822966002629051183705349361757803850414816685720269609664302275592881313061754024148848607603834141866045386460343923103283503227205766123098336741831817548396749019027054080262738053666337797857908260037487885358116181176275886073882003479795995419931764064394111957840119733294550715342504004873754294172857460319222775994707817460403474838966097639076160299863586668221876413344607044110057575654665625113377901302130804934508036012542996186296582968118549228603429814742690417963026138579337850848210389718758638871742463805365034382879268740973881852170226946587932590268404900850612257814731511137483607490738171840365223671825610496365052184512249174089378704121518924431637355526480287310642413398421722008111367908867636907546542792442330293999924426865884085651230492951849021067953736059391425069989481224124747642033776653778100825960392833751621840715059531833652178495819932873730302062957543174549651170265953262243170273351869423208343485695078474298420881828592048138474324531475064259348750269896830288013266167170982158295170516525428818578494000749863186624067055909247231219463321355750179528801755169138674971427769335736255051747238029789239262631328404119111509401533548609016784951654341099577478568803265299944319440992245607952278823504008204534077193469572682395533231965609026424020087723894842223793741176934754644415440890372408416848362095243278627680517687766368416351358415133314704084198162778183207351355395759518535746674575187051085888940855863864038774413728533227498118943182034693554936113908463292064944918484886857731138543653087331322926950939303270431033314850270250413158603403209155541232140923986188976462790063818989860812645487367019761550816658877406557066574574294187925690541550007286602645201300502134094610708437852748929527917927740981925512061131549470499127175565902340022895563395227939138091278711503013029342800891502859653106724959498542588515953547805366295101858017171103254592541106969171591865612759405404439357154419669067119149916938046991916927652034238567074040401171624382199176396889217848466076994717064664677492994124868640943178801648311986870264636560154164482700150233073642272318291117919521517532876727104481129147075297282486066277918850269184619431923886237423036076978782730589792106975437952176407685255129344396863327699316167802190194644077135686295593059635142700998585729299848015935977827574837556159029743277905534149197408391607225319305012330767499728634291573233587132480374201504)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [4639055955431405623320405216422988190795314705,309522645683385090199991918,51427510458054199411788416644340845683515573221694022540342914,204718312339696273065249588471487444616,6896603640647778808313998771926676,1000326886483466784159179257497,2765619114906811050639287421062212106358601374,421299991999851780263017063414176935651983930967590066568026666690,51428221628774438948941720082463525238858446314201557347612362,421299188261110444345563173012687907543974294436406673592961382094,23071475820452495629497978106166959538964795160045322192703848451176854325404728473297,680645826161727554313640062963361338177234,696981374102783342633197795423546388788947,573435903459917797558394341088595656909017952611744108596033778636548270958217248709051494571297473115879,500954137036069310561805299013702625375977,3451282953649760032284709959482556602920466710590876953439540312192746,28272909956299839280964592538812591583018189013556827502572173461977741037,421299188334685198641564573479248138682607678678268009327908271855,224887064042325242608334578,421299188261110444344671121422022739314870417957045407501123499763,3783299521304600310704133355252,1238070616261937829774353151733,28272909954657348149327132937421928886805707915827148608791984647453980406,206044457409234731477950887312011278072,421299188530829657344815104498066829161716081609739901869270939388,82031782162491840312044733356289086773259822625357288414664350961005726560346589952801248961855534852,231612009335765562859371788720423265005621137967701531124298401386460255008520,304684727138066746955478794,566269739940119659594507429348574212634383,170161630516378612798447040503408408337,1897340247535494582529074636935549464991538073298702163683485057750342803973781266,5263476818994392836648084941240071403140953880,291385805883174381720909594,25069929847609084576034129739134748,11419337386788614214197956812252551509120071459,231612340848785964010421865306983099484743874114947218659692030632910115485479,151550166658251634968401382553807140648,28272909925031836967516921451405987414942449123193003907010502252605388588,17526121473371511968435389931468591,7870416797987228882221728076183344,28558900526093807769041019041920819,26566338247969645967157,3451282953649956284503218468776464196423030318256302091236562361562934,3451282952243811935990640415001155799024069503612193652270821823919934,3451282953449015469192190808288357755803134330123020803353909343991617,18760793830802231835648583112401539991731758564424070127744545327562529564954511325040,500954137036049498683407419134532070324087,3451282952243811935990640415012046164967209826204723579215444588804015,3451282952243811935990640415001155799024089314279599677199107734026180,231610684200435713680894830711728899365650142963584673338234203018270606145504,372367600176287973696124897,87698707356630338621878264582629364311072223573993,15543196617675376776660119395527118774808117698952570593875563218698244270267208349695]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 102560725566908613517046917759060784647728047696022423891156539869245124272818680159496499473506681752405518660499920582399618821972366859872383743311322652322259454027027354379991870561478119810542019490925207217888122635805614911890442927284119376364580762338662491219444998866318411110838143184746494146618179397357748262053006925852757116123355642424768530115697795174422333139151826281238001518398403812628316182885606785181289973349292999519590568975089967813261852666081656329197987271337099704500981603529475753531636170961219172792515432811783007021488918431652696325360313330188128584467887021848334739120225406478754841261355748247660528789120426341370302204080803515613162315796554667310282600028891689567305128738821945453347840030826044415498339928811427531311599030726484872222192643522944961064250603513738864269310781961840672219901190807582268620728505583341145648418664884810164805473121401489759038682892396546451384604803188656321787062535361969656453630336842154065660038961225303502441256626823419541089099057681616542236259986643598965615935528501311432973201960364094612608586988482123874931370895361951890445060359255446327913809641848832611902639133097829288100602997790059392164640010698285139366387034693777643099876803224153151557049270283678138920762538273917627197594613750914887714439804197436282401150603392246329363167272352897411650205039581179574777413996350316672082565166592686972773470701366440777050214496081329978488643294339163196594772791748841638341162794198471172332110579498964982081991520982382610673371721783812928465129778081972641623009360664950611007185692549351318207457659134205881509912080854307568208812717911537318584335955048201263439759805837511543636695655113432842250708049871817925244097385286276932873910691593992565066270266228628388013322498541889874257823441120563441614606979049218168672502412382886956279891841487939484923449116610462128860719324722652220514889186015999823224146065521555493490669402166728853315812983890105734509172047315273720249047769498940690616875745382667869763066116022822422902148705902289187086873661858334439188126644549404462972294187093738388946134641394757800434172533444923259372134847927120287510788972811656206888564186600600531155763002358423182685193699456274173407822285132046295478523106844500801616814872316464743459306016760262232686286012266487817984338408751108037483238733327353323117918049585455768807716270004107428451330398373641495753072064423567269370411284926087145461740751879093804482950164319254581576215875947598029914555987432942705976486001823866445585145831939461032442442686958008508222348598052943354145566951137688611376471123522506696489959500562581641142874053331484033828152225397075533254734581269743641139582547892897133057907124965651150470309015340357459168445838668721062363540841724458715964741565463255722924405852424062320355140376909195714536931707803243339454117538188874507234538774009161285874204391718936485211700363205679490191824)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [309513494909229073772886069,33507709397909322960942432741177406,664292331614111342855971296504038770423896,17000250147222664865127820759514401412721692001824723470638768719035972386885424560232,35273525723131891071101,18700263313520691949306989776608906430288462099980071490429030026842612573346263251083,28272572868101218082443991853826490513716239769203650894336508946763528344,85080734143406167983456963770077591705,127328348633585841663847133295741590634278294806528336337386883345188267747967670577707166,6277820174524162456550193059848862053750353334571480561940,153688423061931883197633192854382321987875773541945992313869898072842456793285343816104213,7133802969120094486,3050424501049644292008307177752,23042055352555132662802367977928985,2816295219168465357879777736592556465601814390504162641157494808125412072211003682,5621570174266580777189654016352741439547312828267479259331572452473145,3112722967615994818164119458214797509706185551248202485098506223185669684089239866,24990186706874328769009290004019515,123632970925554717766441227405109934398,28272950358369819684981907802786043091506486568322940811071577799227521343,1372139475992828670176267474721545231415619,28272950358366003109038098619405015602827130947456350910886469050775288133,9318638540931597531098306001391984717091457945559113021769,766338758366386134382501032587099192770191981365967179,25151356629110853625134670737815884,25152030183354346113871488442218830,83085512767594247349213178063123265876,127329866603063835468334907918584037372199320826735158371905774446662779708212516291000681,23192507241192176278683605587048366550331064956456655764292374060367720526764953221482,7009626161335233592859938235415088123716968853826953416589850555257075785955472151144840395870371414429972848,26859486308595386857841,51427510458054199590205275244425442271635256880341275078736243,421299188530829658075565923162188897889640001557660473349504940406,421299188530829658075565923163518288263558497967881411697237211515,231611678281120214459180928571978580540981252093041681259026043184895484672393,231612009672812622058488673427445451580980956460826390151203752076723790723467,309522645737428285728438671,231611678281120214459180928571978580540985240750901648328233652673290875877796,1897362868478936796849610166861648531791761981267127773135730503084053384668297713,8544974929684698946867688945354646792188235532202238102772374659858391939173130574774320411490804,70000468031371541567439626103479513828898181604964730711486150662722121968466521053621936511398099455]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 82789254820455700359500759396819228076975154772227924669046389672512573425360032774527396877208581371945090196515517251786928101501535271997952516104224444942181584031547599135636478964652075706838396065380614847966306646548350065871382363170331808065521104528731790764725264948124137666781841391166642228005943685204429119060136969361701027571521070623402336206692565438515150513620617318177380697542951596101335657444802533149365769640879853613412704032286460755220380479268609510791774634414898646934812677756129373893505756064085037893926328086197644150724946482688375043067635265077556378775820099757398131916175091839742202206316530516650823705299221143422229794184745725377997421102217980247107715371689608011370313708879956253699171108989336885274252659380106383806285253189822200746397334162356904595400211984558708456595183884736907704482523873054206776943751435739210432967491173003077765906703284665799339046920879586006534882602244379381851652129048381745059435210642137379155581889925042915552464076967992035174322533208042540764604291420823066861648674503165302673794165565382666111707872350680496728010490169666631965500962629224093529796699240566112274219219559388047835476878445430251699006899749861930558350814636755006229479466995341276343176296880218090737651293462942163587118732928891305021329019985928756602776189644278607631930282025665470078628669003525361919430559507349431320764263843892424794886948138668061448253513645437802754892603797616963107910316943137013123289768175868269816594155522868416304656129554813927862614394917526319769927877659712234470512514104897177125946405708897396579171555313436916002221668216623278341398752604315101552372592955489853994661235410306768421375956775708302149050345429766319787118117672120219161633774023643081739319127842943064272978950447836041306466440748383755347421437797374389399138491405155236807444390764257869973169630050275944590948139624794005503727033628591002483138617597265869989151695416861951372089184205483346238961440043236177201823334664747304053865261935314660958456277184849387562761154082029929102965713857062002699461254108384520563072134957498275644709321746136021838254824111987817117932457639106333333741666896428650584322928445559999956965594963447637648675419057557979252530461712817373776362756586967345481537285473465402504010557838942776471382728039884195440589432745758587039279924693009347617983452391226650172965631927447714793429979579522652422618993007416201466535511255166996244352021054221442323690120259007507969140590808497383314219253725468496637363038757400849556234206837376812393575545260491164480029903037583366063628280210948411224659281037580666462407629815542406870254225883275047042887641703400922672462072799865760405879576819984403050683243243983372852167812259396045798483686725683450529240111428523231589487165513399478810247798296464149228835223038850170191635874815365733667872153442721733793484365396447295047896948217481181)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [9991724835610312432020018313946807700913175060,28272572868101218082443994046614316841333379237025896793991319678675106439,9991724856215537570159185804920140951163157137,421299188530829659537959612083756984322428710753304759097275366079,947451130852522627860116456049178192427716,28272909946426811937025383664469761728974157025699846024026878414945172264,3451282952444556558955036042544651451511930861327988175848794976336761,3451282952444556558955036042544651451511930861317657963118929399167883,28272950399513259528612125713899066865430475032928591399061692147208993723,127330109592315313679863296028290212614263327805334619434330139690601139862249963753749461,1682719044800919094004246592732257525355409381117133344007170496879341537718015365103951461335,1897343869461603368081373011508547631326794204983070320054938327157153264923622388,528279595559932721629086093755656037421606299039042082727082906460240538652846412042231856274084248055642196965735423]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 11663378290751893074251157248950440470161031491049733427351610244095455475798261669953810917163965443633549780130873649441095123881653966538057262196685497858017419820345542868066487171831604310861042209886819058056251396301254751541447944665234378541776215225042056341647771232829881266978629568896611543497873187239183928460718042467000505751077834401076716358616535816838151593514455273829575054014652311099639809025664943395534090354168540250060879831825148678238891330004006046153146787742524495420199484643847153210412399976855010564004885559311291065336345180878925062089243565706029929561329108249262318679574196905208474931310235911775292570882707895936641843509560344949813538733823351799543761425603027930209341504552689771873715794276347837975981677893955509737323732992838933954079680250271296670826991856772714032248138344342385044700647463172802637722466959292767327103000390416296130740220684047041659872589652949554015917482525588050326837553600803280828248857497090485277031726110469129220895666442996067090939080506937674664725384141714498463610605900121267175169813788851330500194602012882806650666671284635801866299651317344765211915672922872224348780533047804984223132741752580312615785256867365445779575102095655060852933093828741840797130024256801434897724491433154329377787872032558993540577091006597444705218249028969618011738742440457105169191232015014583378480568536113882030858208460515389402914859681541017617115480287815938738785985065506075540417863104293541503677098379604954059323873362767698545558088333836834708940857250708563728132060103875295717878754089869865253053152688646645019981443714338785338657973720719421657462474097119580958787004877153706473876144905210006325765764746628399320507623914614409751876256253052823248404699679570481307057889539886335571579901159128186737455518333876355938778746912769541852714368491083685479346556821934804229635877692787929844673755526608839620775847776955983247965476859091730438135251264279144333237132667811381815892400672240852879270048132672729047222433408401765323721845386392551191249785140954408153170009397628891789075204867682055433284868627102540103098082669394530485028876816026982061368826744358744318758353767296236209124648816548569713172310527334664564601837565310786030779742738268951634643773527767705505553451459865032899252686072948565134181085997840522197359307661790552025479061991216880398222320590386245263067409154642464195004916864197317816115425121045383265986545404699757952753152532241658264798136030723600147619308231928404440240731454568563574633625486315592581162778219907905070326409211432841032221550781990754611392144854633414111151108031438003417987942029975498071203796058648471103286201447197996153573588858234160716593828078308258360838262181122354655303877002190975321020099204602889056960363508622703438719968536045)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [51427510458054199411788416644097417123966907832214360356043824,11240795275693502025762801565176164871501036596,231612009335734297469142018187047244293752348111173810679956716416046755265672,51428123599954792245552480854759386949418945034107008561626289,421299992196062104461672283389086692497449974403508798963875495362,11419359164856608391650577881534288824508104134,305891292405075822214200775,127330109592315313679593689978194357066983756634197482518182444583837426942781651988299263]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 13598115022461488833342104178919474367923615845383121781408120327223064837215631699596571034178528687439417222311766590931859945811454416136358308972383886060902085225169150134164743797510363140555181582410515996261076066172755092440228758964422583927905700659680731119812466288445274057644468473498175319619512109621303429144533039851116392598745046333628555835626305310893886716212721737877349859261924905477688749982716927427479632542556831689734074977767330438873367594709826873721853914947932347662164686585685287332255690271275605039634452361415048937000293647127621362642835267904139158358666507640971184939502574133452094715872657038308842002905342016954766852835496900965072154427639117384665697785098630016757343299589802238946886861873015517198598235815211701584011911053457641551551934686646024675616971643936588000228380392509881105915518951498053732446504407343271407346184032848466073458675611798710827369271029639724972626045830878103963210412532727917425087130949504252224815434987526554001194739092923107456738942030296414663791488979453971372163987320071239336731983721877165096483751028248434415199121423762333245592790504521379944768254610804969816349263546032842407762945731978096120847681764782517198579028381416648920227954486987330814993826844143298763006230859803613530045310727064904808484491176481420375126351645409316534206137542551420042806821118473039143542400138069410803285005406338789654517090778290294261160970536102390361591406456148824211475015509182083248329038251190820114833609258074305393182681808699607359711695585181627036578961875772113588047967068434161818925733465938967158255895879076622267171406066564629444618169263558217575486442082725790580591775229846944401250862635424525027681890289362901475197199681016332729100887158952898080523961535425072459742857565428355895259929340243400150526888375026655479573295242959676091593005446311155225443263000774433573647605342527232546236385898082239621697575530715451682429818366168597145029239743457250907002570438027439335057339291068601777700940736021485968871354175385461938830197839414977417680675994573704535967816974908017945311740909334096948048725951663663535537255752987812552560737153520964872383524290294654207308774215969534400928317141206890927470873259372919838219970970665032706845156340261869819488472771458926285861402985162392295156237191034583795691433494902295376269511174247207332699486052902168289444947295851650388634988874386053833241165781276241626861623640104155140883288087325899290718579104416282214943193413310019884565744955885323840056877604819236755225795134719432440342496652511492215449342519774241418570170019057769724467152526907219943058217393671810587648559860043384199779554137295511578863616877692414742376)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [421299188604440331697263403739372759744123982450750596215548591641,51428221703620862361043979905894371642755123828551117941161638,33059411727627567546024,3451241805188136984927941548493388848492195580472548664900814228995755,28272950358366003109026125266973540563202190931539771516226124692637662892,28272950364954248321333121918410138421420687439893631891430516307685981869,304674986644530335118048942,15543040978631552976136861889642645568339681151796373505536904803615358069364415413979,1897340249633679403365674259647847249306748319857818041564359411298147864803196680,15543218835280621493813032494675618912967258822657732937990075784740995780969715351421,28272572899366608312214527422635017818429281672234538940210360667660533643,421299188530868573114287723781466177854759526008298246537869180831,28272909946426611069700999948059994742900984975734004520704821885118889927,1897362868478990728257458926178365251042057166203956358160065608198595789179502569,1897362868478990728261275502134147787122233989047455458295356031270676457149349878,127330048883912432067689875696371035293989980835571676292298175589631392248586373585354751]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 26376450373382146733399901413285105370548294972999833137691601224238451361996160474329133768465195951458606125818150453358839659545807681397058678795788060806887075041750344529586551752627047673856034823638710469203294948026554394928684848860652197560277211943245561541644627948458432257961637105720442704532544610788419183045198920424930581584722712188365841306177926393576955751992683601175029496473660559130876548421499169556029190341280885739806417778537669698460505169152096466925557005053863128387666658397075262576138576389309870594294570854587132783802225987958976605491200457635325932275010773290735108110103789885545796710177236792718399958890174154981672503698352565976013869678881872053736368719914787537771500971289552732255709208761669679668584349599217624035928512540343841487956402306345201512867368608940436996112474670367590135728360633768660154086235985312413846457558081180754288277470921993759281837993698389347222208478030293831038438809634406996103207878121615205518436989296477803833149277482190172788357940101848530261802135710743188674952995376577469553742935151626175077820440553677059961309616091793293950440235028617872220979933679487012741958653954557551790635368851618647634963299723576823592205368714046127591149987774644683683594433236437209150272295098054387503879796130704564177929730194881472501225410332326977202160761699251006343261850468886091872147765010794105141745890344726872285294873472703305975811996451322782305970809204228435510610828602016316736825413347246241356048958837190074223075247859890532000958546564381333971652726405690130412749512005925155022196739133773611305022161779566544207413291625372979564808854311384913510993315130649084286561763567719313120275030076394550343404565883975960969599843487535981291663850272474046485158387890633428121550080260208605773548464600963244888441529263097602319128956338787235198043866983163011469411713004207790101165393812526455591147872583361421426796314989030518909849016497173978858768740673617024228365413872930006640804267126293187826513612059094932764359858254625552916171444527718378696448860906909804465626514378734164069278320526839252453983335657429877230230178719282991855836853315969899992453338339938290229809237369476754806758342287027650824101745096161012719622434457862347546817293902238525952583413216488781344225686342986912020341909532629102905943918169683179626066003840658060262051940654765569331870316011562438853161023157461008829124096361421373843540521317803714988571113812739298230210769928509552342312364972653165066369524439410911745425128768471710523507695821136328910647620203260128516687285502367933163154609461108086619654130464385389993841483412332226300115853145255606339147623658520599380916988146489418781309017497877492704934794301326595390718370703158403728665154048839467169668872912002178584714471241971634061741)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [51428123599959542616490200656917258038911074952184843473960972,64474698045615839901303112747602198844,231612340956637271018853575355734928964165496390157165477062264675262207541581,51428123599954791353500890189591157845538627416988304226042200,167500902310536001795121076793009684825,3451282952444556499090467163612207227621331352687572145793109479833964,1897343869461859494157331773638018257854101098628168258463925114049398866438832566,51428123599954791353500891518981531764038875893779264456016361,10715136827099905593899747520038707070594366852279820001645181788002741690818640984701798234771890820916662201780860153904090755821003424787601703423]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 14138796418793385434881395590754261733786238829006447201717190275474029634790431954340219097806267668142955443578853833785674971235443762083244519309230702418120319364464706576404356786222996187209808019290277336924635349599671821908420183324422038950713717514154355873997929195606323270864852611266514928065569936500868380189100531437404773474102661617231493070688040855193259923084809252818848542578412037849558867168756528149814800396646116447115788645783332003271044015239773754727196974269008277070496638083082621298704010551489101356776789779326206303584097650941428421206804181028510702811188779962894583752509567669336533864780873321308927295662373549565560852026794767516053707999918736824485829356983440796875787951604999815926394690589606111401619246202341216019628843822733410022649161669768610915069878461147242797762888776033218291576759906149713571748395853944623224425994366760477948756254646913385965391254524719202074355343723151570462044883460626046476627448158171941284005058155109714681320792002112667221102198487680790116389246329457584840830323001545281448823419350089222394641946330441956813832934893669721421568824430220883898338558389378436254144118071075963223995421139660401610465783050500856581892084478995208249440414269625465714668045969112645105930891121938782471979298303310820686849652484023674449416788826580566840445692503689278654637768567706286391821035410542120583724507940821531596797116136467329373160975068507042952621391587097006794915373282257398401178673298211831050925528832770357686291089259518619982529747015143727764394586305238020989732829480442182038170641578850089324751778831748525464881048253055459095933131514383542727512406748699895056463694941433643839326731237119958867383598021710331366997317876372879828029815610061757596661203804132432998416819972726583983461183348868239518690072576389216673992091371238823023884462314610298506781257215236407666694512033786293024486899304602824238876546398868341854512060813477005912630542935246261153577279580541279994307354699119745021914442550540365177443239665718460091914343844050972234061031012067690819417644104499527809141964117930142357137202933162965657825292871266820648530211955220942032096946152907903878053176730464701427580143378936607090197165162448019456089971172171744926350184493643788307012908079530939367630969807625496744282438081786800773612910732849979528039929441580480003144204204352124030945157240088945720905299130930864011380794928097043091030912784127535451173816484755172082188621098250850867073992725015152104508312602365662630009829013263261192570316895931619295992123739530643482573369266159086417242112054536665131817954341847001432045264097517565133752435286657721707398389856706568889970264786641699870404696473463669457602112473160352267341797603427457184114919572704866287718717705628227152224479579131176862311041732313725)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [51427510458054199411788416644097417123956429865383521961132694,3070196483124643542324197966490,25477202340334721004117414533579419,39881627076877574323529694068979253917,5709671415981005778008113372361524648948744887,377257188291312269121434793590469901293744838158311326115808963838691247047354,189005658092542823871123140502271732520876217065624264534660877739775776875925399913022140,189996297810772181589225133608382256370379616949150770498968925594530521826928347447083718,6277847112922341739752781390167698680278971632720112698070,51427510458054199411788416644259716014877525901727325083321051,28272761658493222423643127355952605201533994597165629753037020311271162589,421296777829524118436215318685189624113889297947704941548881756894,51427510458054199411788422626596993431143102324439920625500895,51427510458054199411788422627165019777350183933799228458844896,51427510458054199411788422626596993452905981749661394185143009,3451241805188136978941630841991455013725473059937022050603031193371362,20203696699860567391509100359107299,51427510458054199411788416644097169532330502481968402428510949,231612230272548246213577301370590375893807332219969668558250919467006005527270,85080409585215454872048505741248348907,2297546659385288802382179723753634638374193095726506439079614688852521762624422637,499305107032317927720141553,3109858921414632362676747092722,10385851600773387999962795708039926,231608916935485178531381181266546565610631176825201550471086181643756235440902,51428197108845785094719986348911110645787840258918517763392266,231608916935485178531381181266546610288363436189722360923394553010915063546643,51428123564036927114456620071817399396707094181776718547567381,231608916935485178531381181266546565610633833171792810962115416040765620405014,5675490067600882056778988046526780700894587112282907784009821459497751,231608916935485178531381181266546565605195960954159839926402189841023730074394,206055327889384462457910144956625961756,287144239879220356423263423633149575970,51427510458054199411788416644097357708890093953892081711629091,10013482304711272346437051133882227538302774175522977828339001889449362123365586690129593943802662,299846663108712359662404392,11062389314104770292510589416901835022354137901,5670102014630916698577060984357440378684770011762111054337241977593433622886316046882113288618849967614083898,1682441102953463015569633340165081523176253,2080038451824710703395553803012014609482561,51427510458054199411788416644097169527494799906071427599483792,6277772272711694291358247758970546667520376906897586832289,231608916935485178531381181266546565518073041685280466663750294306369323549604,231608916935485178531381181267643985363538578191962235589111405365054982112185,3451241805188136972954588849360406181970996620114482602473149632005095,28272572868101218082443991853960447431407478955908951663376456182437561322,3451241805188136972954588849360406180591654042822760388706540148671470,231608916935486825442058366978763136178430999315720640120866992875506326094840,1897340247535494582529074784091050946777791361513432677439673141092455638131852287]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 4252451217538272130793755198530931856139077756344506860299242777842011537019127074998896919133019370665615919474325738470334595754635091968652059799827605413295097531714451435384585620711880398115369500584121925712046389633598238258439836665017589492617280905057424357107666016947877559904360356889998176421439415532302665890018773320368105063552865646124652302582584306986859049969414422912647603511304706390864025340394301061749473474456921331432092626781772068437300064749267253637222023333970494579872806772935127475092466818445605569783229840541479484130126097085293345135724839685093181280231288245133787238776110712431340519262837467834276067419118663599096756821539571074002599361530419662183253008410986080481048141671063990718556306659897212167585745485547528478840364146137285513309553790494294199180743501207440862089958980407738036717158349260729987208058269166552617183202612283879059319166356709900407768191621801806460253597885180500763104547786229861383004157345149573944682723403006897738177472753543055172721389006819114919575789819165546048390059684220858088355167808289737225032758840894331430452210994045054655829119150961851769885999593847397114299586127562192991184378400960647279152209142509711719848391383068343728733383379856637262318817808507826487110166962130397261096509430655515940761669912894888741813191151814428294265205044642414237222433688785799133942355571324351685969580365917027511719069838372050394311269346705806756865044094471435259976442721884355364770466689656329353448076824110100820076082191690859134805550375103070668701188075149002435662020702127416763762517500169869065432737282170614511302101828062803644896524993506327994392400900781887160154921584647936835051539839157603465934091511259835195014269996802323863436195837976835441513919828334928243543146777824934722966162105787463095410635689324438117670776814524201735587732595106347871953979017526797738851295128375752395746514738633133164292849299461528787355141199788869520434719511716793068573008337261506869922951181170103226104574139106733785556729825334214653891097764176000441557299116480534912720040204753362620693695489746015883112844880209669977067604532211565525649071295616333649704327129568801448682166440140605865267569645502079584800111890222885417225914536121952324331356859047321094769225364224963402478629257282126926931388152179974026575574586777341113757851208722805709634444975723766564826520840460759844173125274541984938784998611184464685045932932848101141176726520985738943902234808204517473563365669444043131888136701821804284011706625181259388986312690049541965984951961647661855207382157433084596661448345042791190554018101144968459264412195903836035469883123325155020264341371332762159371712637026708169365021922220685224784978175733738841268249090639447867732874519066272107031728423999449524818131350920843281242540274150405792706298006613646867109433761087148989596486293883952752380419260685103472143678956438755385897187270346062074213886117078596951817636036848583692268613204105412366695061116)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [117301667346768088359022243202457916942062259344058714036298989431538532583411527925433662855348798711,2297546659385288802382179723753635735794234544627523208777932846806987826155275512,51427510458054199411788416644340845653290361732047226222331353,3451241805188136972954588849360406180672922405475758180952476551661048,6277772272711694264134328203654888385410340215165708584444,108555435044727801137627252665859245791313099517105772166741836420680126527801740667309531160407492095]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 239182669866465068147830646416166784583144068539406813680185985325010423634004601168058608062207784916738131349744371977865237970343939442137328655011264204821920358130181099502769170320382681710678947065962334092957927748918610358849573636019230941627176739008391460380326502640348391213375491477037622791809616464162932288388985592251438428223325915255455156763313663943625097369492120249028069779122206838112779937552871336401705441295595020719420558333743748356093659109324330742719507607514047500478283166275136612135289667017817989972729715866279399985142028218221443493650895315162052307070629913713259122883093840147683904976265355361707262934247732554225301741493065642345274447578179572415091934915039895078468620616649647810165174919482336845929263679889614702719703372439778683448410385899106828294674335126604900152727941878670826046470434451162131739962838084975902047681286374278587254778511448765537951577222212465195157649719415743317975062283812861357536527016220979360700785044071741543133766903124506202577424392683185632451224643835312818772996522549067692166403107272244708863448145655267584846347663046146067744507873848452801439343628030482328199098947583209311562321770886150886829523165803139457248179787133050577576575684836511807881636938829239413369126195776286359453582461428585154477639880338517570018341140234985606071385609371236660834705434724866870895622636777667799318206447890809675650653012176394919565207431626797213442998914058994598385907304914993161002097828270159952217392526521395924446466121925978111638981417123513641207939701241494470436407095806101180334462431993492376184376016617049918847235842108956819083540390568722352012286522628306958815784528826632001386294188854801384860357592296393945398912173500292097188321734101792678057965001424467693881147714676586230995069881799127390922798153980622330892232182147982931383588351908684689942770342512343900932147177023125419800560063383635599751932143405768876571981797578006914429129827415357948186079913061251057676505321058276952460744468298854210355374499985888374710736060461775982496101319337529614531384993101076103846633028985351763262551803275588178159285886512343059057132873006697214394519016856861607503329371534992260022492814946968808202204327306597801487638261176446082017707425976100028107878364837258920514579097681632904907002551651658316763337378249375555909437062598294621115652399672094649804731561264258890262390044163879476888400167196555235251605520274998902437466864053518167309774016938149484059108450321863611910482417023649266073571771973701494311684578983634110498792810450668587620641476011164819369566971420022378451888945841560740310966495957442458276233568000594946570593045604547533799003871277165917895789671998085053136193923023336352478629827944748924061486864)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [51427510458054199411788420632754999753766931965651671686498017,6277772272711694264134328203625142760896373822242427946722,6277772272711694285913729888235527621048126797496548509411,28272572905952844851966199605744043833847831850807065959675742702579664612,510157840280031927267630651868023081986919743863265086414928004837,28272950358366003109026125266705866267331324662127387041314861246348838635,3451287885542724988894790681970930942945743730466184620967532621121318,374785746963422411935238067,1257818414654825876939076650932,10385851611652392138856957937502134,10385831804610435425213651778193335,85080734143377150074437397927974029240,46051902867591829726737645701961657872771586689246988051174147211760945081,1499385806930815345334687707115158283699725061472673160843126424651280175970840998463737579450,5149771107591444580782981252329897902677483640027188559750313108490172,4179213027574021548174968709197191198425892728679387704966791494846399,5149771107591444580782981252329897902758662797254210811554603480303552,3451241805188136972954588849344054017787626924957668072868738860238786,3451241805188136972954588849344053353011330106525247322300736911361988,6277772272711694264134328203625142756174025353771292215237,51427510458054199411788416644097169487591835368845525870430150,51427510458054199411788416644097169458578206029959972902586311,51427510458054199411788416644097169448905913777073040923412424,6277772272711694264134328203625142755583693488224067241929,6277772272711694264134328203625142760897040354987278780362,6277772272711694264134328203625142761192260317760669534155,7700023926933359376133562799388947423309576562434429077452,6277772272711694264134328203625142761191503686632844740557,31585842524718808028274397414629012523766770383612511567463579107639904206,6277772272711694264134328203625142760896968297393240852431,6277772272711694264134328203625142760306059971093712455633,6277772272711694264134328203625142754698033573515078780882,5149771107591444580782981252329897902758662797251849628313168657696723,3451241805188136972954588849344054017787597185376307446973475364587476,421294165672380001581370709148444012729559240602007287166621632469,421294165672380001581370709148444012729559240159069245618482989014,3451241805188136972954588849344053353011330112569876492431476822820823,510157840280031927267452235009422753714176813659645513753240192984,3451241805188136972954588849344054017787587290318473901246877755426777,63078596009438080009307925854278867676617516227247266146994138,1263109528548369978143285940037445344596601362151630221911675286669696935556809664319522916315,3451241805188136972954588849344053352686207393396065676481664794937308,3451241805188136972954588849344053352280559201323032159881140044974045,628634168407158762302610016153551990072924130776812355647351736286,51427510458054199411788416644097169499681683860802176323110879,5149771107591444580782981252329897902758662782745182640896177156835296,421294165672380001581370709148444012699894619283061429433350932449,51427510458054199411788416644097169528701511449864466777163746,421294165672380001581370709148444012779122785634266548756991100899,3451241805188136972954588849344053353011280594968009839243308957616100,231608916935485178531381181266546610288357452716540905392608511872883053184997,3451241805188136972954588849344053350739343665498877041703986050025446,42076496971840464985175226325290091211494971624420933027506833204177717223,28272572868101218082443991853826485067868815905831401990455610439925417960,28272572868101218082443991853826490513715996112898195177551626632889812969,51427510458054199411788416644097169533531016514201434509330410,1897340247535494582529074636935549465705270829948084797341772066051212101544200171,28272572868101218082443991853826485024663875975528160342892011464355137516,34236113121886384522649343665743390297507428321460666601746646581751236589,4745371907584184983862976026024603442654105634540961816273421870221294,47710020520123968343329815501311129825244823878408740130825557894727911407,82964454307143084669117927345316144497969036190494917638670320,2786739291924752414311445085901831560154175917167720245778575616344324886112421877,5567650280932279497600319986178702178118611749463461476723181619169272,190000547398973925371567769931303727140940459668073838163425056196619372036772194685995004,209392207572768270903452372452031504632079132160278577808757514524989251467145595881179135]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 2603328154546092398423500530646305903228688703407988233133739759831859698839807829589093750994193930020308473861916804843025033095283077760037870073268238191249890503933281077858284226193791218195655985090351296959655848642563248985894872684917026841953026248866076771954971429296852795489451456479158107443508396575127923778498896513781657033281027289154948233722490843729455706743451578339352446937324189355030192433158785338790100183635688799653359126065135452922867381759264220749020213935342092201373506563014771691380998821326433826810180307040519388940600120232025430866166205913937381576837202487670372505750087526073322276037617544382860751289171648119659322054918279321470774393186325282432163743317509007154229535925054028346417618079052460145970827035041806631338046083600852059886223685118888447095903690717663000510026900770630589089849152854164926703749596812326916448637860930626814813975900298480947330132331322311678048584682094255162513526674193056508832034852786670860575031751968585315154528014398161426226842229786477108071896439894490702505991322215085464114729987102128264578125596679793041837730371373542809633243999397052262421591342058805114999262103957107324841671955513277228645642858786347165045623872062923255986051283564283560417302696335227317926601044106763269902056744666235272317625205200034640967327764568038231566439952593199644055104775980428999029228982058103538092358311446450779246918662527624956951298100269287208299361315792646614586771368689184192895086275781250106699079589621831766827676646265392812529354801433066082167424698933809017840899138413021080888283309393990086691576014316513770464707519475130764699151535035928385433577295999537502702588078927088696040381468733103063298520847816133301107921335787545704059599822717538366577381224201828057282541553666667461195132162712229939753173974175008875702764373321144556618139925458244585939668302202725328400749870837162640663049172280236476934373155154479447982489732396011287401912664507831686461423208437331151971111357354589103381987086502873322669789793921437387348090593962656695140426024762288922676157810919442796937515140191736629009655049308287229722191279122032672821028168482370708905634381796097266190225875973631247781108148770418028801037220081895646067043818223451865253680005927848274859457051862930292312714379852291669949142733709452404938766081111325587809611809360229439250671126605160307033116967044023199794667239466712608930042335122780703194746654940131086829427940250368537319345697003085509540095667617736166693355615176829106728822715491906893340585080441922682416414363654008765342303889959791491831956332231839585143875462176101801882408811776232747727857333253364765024207150859230835495235233722968204925219719939330896952746742781794999121254366119359264458149255903987195196357608800550123861150510476997325190939683352888751240379156655075571208945424538150803038409259439657237714517347105763522860304392973158482726373556574058836797531411128527329024231466510195578199557338148000801129844386896830211130161831820367954439630263934976503367120381692368025)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [2334600127941229984917722438956414768932211254295503701401746959406406150199887873,231608916935485179334899279175599449306251741131875463391868658850680775034933,3451241805188136972954588849344053353011320232026531479696715769890881,51427510458054199590205275244425442271634814032382716483127363,766329623133751741227334985794084810202148487128074621,766329623133751741227334985794084810003990103523772899,421294165672380001581370709148444012818765882881902838942358489573,6277772272711694264134328203625142764734071208709922408939,231611567623968102873059622362672058564123391321943298016301236379334405442047]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 25491051598619657884439857910266351294687198145294546757014668358577808786032115219094678378152263788363099925171217692049198000303247045532049388089314220126903296121081499798200224718443000692045680755073415536294876993987373048817776292783274933180316773433364893730419239630777935457996787805445670033099482372009068427381604440312083975263326751670715381940807105585928058365852733187263442020532523589711993326651139113704529710509702213996580286849259456753411542767317991986360546439760950693682790457358689560265855058547175827653794936104926129197082032429206565813562345323250973766482532899666490696109277090672031383983534993871534002277976612721526791562677588689119409722626076654747812907842980111655281095748374635224633107855635279077232854200592775205880938548359119850957754796170231849627446080625983078320989079692696793426289401513490036135041659575204782698992833389647279958653157011901452959534729648566532003772996221478198544083342520005538136817544078921201279545926109271058815506685207760835698143592855913471814579757373053863069354512043791971320906974308459898979365492758358605416500715910713994558805409223089395992568119262521547698374184977485025452821426603584381623682348900554309726963089412973734260067486756912784046039648918430506710198734002005320321993894338589624370271813885071722350602243969031046426577881872547496722157563339783098597196469963545280004345507225607507471586319067899049881450859617877460681086043875097411678792302401240473128425179129471922466924600076267318587617711681089705026762051967470148648237324324067157862249915349987003344104905599120528786751785269943382220041217573772208058302816671347308836761332179445685893085184714768167990241349744643979597384674189723074786797848283876176525586744983525236592655535953755785893160639356096921065924787296924883720280093512434732725024125638016771327222540886742628463448730846030308827822902743616506982282396492973555098176078263236116114814614413031430842000220933169655021277624868882056598477033811412695794132647465652645301793484204840561220033223957409359263718762979014899420818000090055341057934457752991138728987631107873718995345417411959363240020722363394456031671345825547375933173731381905661463341591200976916974491325849542650180202512656711947028307505382097418480264431245907328948274348947002935700026352800208165634668889851504315132340722792028108808679221343079604586835226389900750935302657236774519466587426944378010714280038437029067400072572277818619688682910182168206663822196152591042688604737451401321662872971001825776350411925733005322432289255513963375543147374248765452966671184597612312025412128176720649710972323078601360639399233682742003798502284720907746545617121800076458148285351650493424447522084707157760697445949686797466728628448231070548366894209016580647950008858207332505487181)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [93546096573944304349039915258066993276745581251122]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 51 s29 18944 (Replay.Compact.unpack 51 18944 609910088173518359832784037617381336776260109620424485127297984779508743908906278617480452036715308573955714062436312126232495025403473840773815519644469510319575296156565965115747443014368200820625102362868365911993906733944093184235725116620922782237130398605908153696)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089264276142104068128842991712016946929274721267851278672537875656998912 := by
  have h := step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))) 18994
  rw [show get s30 18994 = 115792089264276142104068128842991712016946929274721267851278672537875656998912 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1.H3 := by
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
  have bit1 : assign z 128 = false := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h1.mp (eq.mp u))
  have bit2 : assign z 90 = false := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 96 = true := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 84 = false := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 94 = true := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 20 = true := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 63 = true := by
    have eq : assign z 63 = true ↔ Seen z 62 0 := cell (x:=62) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 112 = false := by
    have eq : assign z 112 = true ↔ Seen z 47 1 := cell (x:=47) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089264276142104068128842991712016946929274721267851278672537875656998912 : Nat).testBit i → i=29 ∨ i=41 ∨ i=53 ∨ i=127 ∨ i=156 ∨ i=168 ∨ i=180 ∨ i=182 ∨ i=189 ∨ i=193 ∨ i=224 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089264276142104068128842991712016946929274721267851278672537875656998912 : Nat) < 2^k := lt_of_lt_of_le (show (115792089264276142104068128842991712016946929274721267851278672537875656998912 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089264276142104068128842991712016946929274721267851278672537875656998912 : Nat).testBit i.val → i.val=29 ∨ i.val=41 ∨ i.val=53 ∨ i.val=127 ∨ i.val=156 ∨ i.val=168 ∨ i.val=180 ∨ i.val=182 ∨ i.val=189 ∨ i.val=193 ∨ i.val=224 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
