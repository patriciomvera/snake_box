import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 2348851203) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 9866109059))))) (.fork (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 10939949187) (leaf 58638879653990817760051331)))) (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 11545744547843)))))) (.fork (.fork (.fork (.fork (leaf 20341837570051) (leaf 20342374440963)) (.fork (leaf 37935634227203) (leaf 77524764762243))) (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (.fork (leaf 108311895646339) (leaf 108312969388163))))) (.fork (.fork (.fork (leaf 7231862348606289805445) (leaf 1105927)) (.fork (leaf 39033266823171) (.fork (leaf 39033669476355) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (leaf 109410601984131)) (.fork (leaf 109411004637315) (.fork (leaf 109411541508227) (leaf 109412615250051)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 13745036271621)) (.fork (leaf 22541129293829) (leaf 22541666164741))) (.fork (.fork (leaf 40134925950981) (leaf 22541666230281)) (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 79791760533807327459983364))))) (.fork (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 7379454317793297612932)))) (.fork (.fork (leaf 7379454317793767399558) (leaf 1138699)) (.fork (leaf 41232558546947) (.fork (leaf 41232692764675) (leaf 41233498071043)))))) (.fork (.fork (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (.fork (leaf 111610833232003) (leaf 111611906973827)))) (.fork (.fork (leaf 1155085) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 24740957888517) (leaf 42333143932933))))) (.fork (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 81000834017446539126980612) (.fork (leaf 95117487743109) (leaf 112709673787525)))) (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 7526974222789667537028) (.fork (leaf 7527046286980976582794) (leaf 7527046286980775231620)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1171471) (leaf 25840603766799)) (.fork (leaf 81605370723237347941498886) (leaf 96217938927759))) (.fork (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)) (.fork (leaf 7600842271574514024582) (.fork (leaf 1187857) (leaf 82208726765350394861289480))))) (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 97316510998665) (.fork (leaf 114910844559497) (leaf 6493974569610265067656)))) (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)))))) (.fork (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 82814444134824463330082835) (.fork (leaf 83023128322179) (leaf 85222151577731)))) (.fork (.fork (leaf 98416291111043) (leaf 116008477155459)) (.fork (leaf 85222285795459) (.fork (leaf 98416425328771) (leaf 116008611373187))))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 7748434236364146507923) (.fork (leaf 1220629) (leaf 15944596496403)))) (.fork (.fork (leaf 46730922074131) (leaf 46731190509587)) (.fork (leaf 15944596496389) (.fork (leaf 46731190542357) (leaf 46730922074117)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 46731190509573) (leaf 83418980840614172431630340)) (.fork (leaf 99516071190675) (leaf 117110136283283))) (.fork (.fork (leaf 99516071190661) (leaf 117110136316053)) (.fork (leaf 117110136283269) (.fork (leaf 7822122132367603810436) (leaf 1237015))))) (.fork (.fork (.fork (leaf 17044108140563) (leaf 30238247673875)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 47832447000599)))) (.fork (.fork (leaf 30238650327059) (leaf 47832447049751)) (.fork (leaf 87421443301523) (.fork (leaf 118208171548823) (leaf 118208171532435)))))) (.fork (.fork (.fork (.fork (leaf 6715326495144419672198) (leaf 7896026202252887867526)) (.fork (leaf 7896026205551489900678) (.fork (leaf 7896026205551422750854) (leaf 1253401)))) (.fork (.fork (leaf 48929945346069) (leaf 48929945346057)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568))))) (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 84122774184073) (.fork (leaf 119307280507029) (leaf 101715631349911)))) (.fork (.fork (leaf 101715094462601) (leaf 119307280507017)) (.fork (leaf 119309428007063) (.fork (leaf 119307817394325) (leaf 6789122479188201341064)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596)) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584))) (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 17044376608787) (.fork (leaf 32437673631771) (leaf 50029859676187))))) (.fork (.fork (.fork (leaf 32437539397651) (leaf 50031738724379)) (.fork (leaf 32437673615379) (.fork (leaf 50031738740763) (leaf 102815008776339)))) (.fork (.fork (leaf 120407194820755) (leaf 120409073901723)) (.fork (leaf 120409073868947) (.fork (leaf 6862900449933387776138) (leaf 8043492070650799079562)))))) (.fork (.fork (.fork (.fork (leaf 8043618172539944263818) (leaf 8043618171440365453450)) (.fork (leaf 8043618172539877081226) (leaf 18143888236557))) (.fork (.fork (leaf 51131384569883) (leaf 85835946946058649289785356)) (.fork (leaf 85837127663781805736280084) (.fork (leaf 85837127663781805736280076) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (leaf 1302559) (leaf 18144022454295)) (.fork (leaf 52229017165851) (.fork (leaf 17044242358287) (leaf 52228882915351)))) (.fork (.fork (leaf 52228882882575) (leaf 86440483642843358226989070)) (.fork (leaf 86441664369572614550798358) (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 122606352326811)) (.fork (leaf 122606218076311) (leaf 122608365592731))) (.fork (.fork (leaf 122608365592727) (leaf 7010483411371519295630)) (.fork (leaf 8191075032088930599054) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910))))) (.fork (.fork (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)) (.fork (leaf 1318945) (.fork (leaf 18144022470681) (leaf 35736342749213)))) (.fork (.fork (leaf 53328528793629) (leaf 18144022437905)) (.fork (leaf 35736342749209) (.fork (leaf 53328528793625) (leaf 35736342749201)))))) (.fork (.fork (.fork (.fork (leaf 53330676293663) (leaf 35736342732825)) (.fork (leaf 53328528777241) (.fork (leaf 35736342732817) (leaf 53328528777233)))) (.fork (.fork (leaf 53330676293661) (leaf 35736342700049)) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 123705863954585))))) (.fork (.fork (.fork (leaf 123705863954577) (leaf 123705863905425)) (.fork (leaf 7084274890716363292816) (.fork (leaf 8265006124671624773784) (leaf 1335331)))) (.fork (.fork (leaf 21442960056323) (leaf 23641983311875)) (.fork (leaf 23642117529603) (.fork (leaf 87650737709102135901454371) (leaf 91820295217283)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 94019318472835) (leaf 94019452690563)) (.fork (leaf 98417767637123) (leaf 124806046703747))) (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 24741763391523) (.fork (leaf 55528088969251) (leaf 24741763391493))))) (.fork (.fork (.fork (leaf 55528357437477) (leaf 55528088969221)) (.fork (leaf 99517145063587) (.fork (leaf 99517413499043) (leaf 125906229436579)))) (.fork (.fork (leaf 99517413531813) (leaf 99517145063557)) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125906229436549)))))) (.fork (.fork (.fork (.fork (leaf 8412490009117514285188) (leaf 1368103)) (.fork (leaf 30239321546787) (.fork (leaf 30239724216359) (leaf 56628540153895)))) (.fork (.fork (leaf 30239724199971) (leaf 56628540137507)) (.fork (leaf 56628540203047) (.fork (leaf 88859811120685952352403462) (leaf 127005338427555))))) (.fork (.fork (.fork (leaf 8486322021408760414342) (leaf 8486322024707362447494)) (.fork (leaf 1384489) (.fork (leaf 57727112241189) (leaf 26940786663433)))) (.fork (.fork (leaf 26940786647049) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 1400875)) (.fork (leaf 32438747504683) (leaf 32438613270563))) (.fork (.fork (leaf 58827831877675) (leaf 32438747488291)) (.fork (leaf 58827831894059) (.fork (leaf 58827831861283) (leaf 90068884478223274941366282))))) (.fork (.fork (.fork (leaf 96218878664867) (leaf 102816082665643)) (.fork (leaf 129204361732267) (.fork (leaf 102815948431523) (leaf 129205167038635)))) (.fork (.fork (leaf 102816082649251) (leaf 129204361715875)) (.fork (leaf 129205167055019) (.fork (leaf 6862972516324592599178) (leaf 8633859947400709554314)))))) (.fork (.fork (.fork (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042)) (.fork (leaf 1417261) (.fork (leaf 24741897609229) (leaf 59926403964941)))) (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 130304007577771))))) (.fork (.fork (.fork (leaf 130304812884139) (leaf 130303739125901)) (.fork (leaf 103915728511141) (.fork (leaf 97318390243469) (leaf 130304007577741)))) (.fork (.fork (leaf 130304812884133) (leaf 6936768500368374268044)) (.fork (leaf 8707709976289488486564) (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)) (.fork (leaf 1433647) (leaf 26941189349415))) (.fork (.fork (leaf 61026184060971) (leaf 61026184060967)) (.fork (leaf 25841409253391) (.fork (leaf 61026049810471) (leaf 61026049810447))))) (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 97318524510375)))) (.fork (.fork (leaf 105015240155307) (leaf 131403519221931)) (.fork (leaf 105015240155303) (.fork (leaf 131403519221927) (leaf 105015105904783)))))) (.fork (.fork (.fork (.fork (leaf 131404458746027) (leaf 131403384971407)) (.fork (leaf 7010555477762724118670) (leaf 8781442908838841073806))) (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)) (.fork (leaf 8781505959233624260750) (.fork (leaf 1450033) (leaf 26941189365801))))) (.fork (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 35737416622121) (.fork (leaf 26941189333009) (leaf 35737416622097)))) (.fork (.fork (leaf 62126769446959) (leaf 62125695688721)) (.fork (leaf 35737416605737) (.fork (leaf 26941055115281) (leaf 62125695672361)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 35737416572945) (leaf 62126769446953))) (.fork (.fork (leaf 62125695639569) (leaf 62126769446929)) (.fork (leaf 97318524526761) (.fork (leaf 97318524526737) (leaf 132503030849709))))) (.fork (.fork (.fork (leaf 97318524493969) (leaf 132503030849681)) (.fork (leaf 97318390276241) (.fork (leaf 132503030833321) (leaf 132503030833297)))) (.fork (.fork (leaf 7084346957107568115856) (leaf 8855301943827497320616)) (.fork (leaf 8855301943827497287824) (.fork (leaf 1466419) (leaf 63225878470707)))))) (.fork (.fork (.fork (.fork (leaf 63225610002451) (leaf 63225878437923)) (.fork (leaf 63225878437907) (.fork (leaf 133603213615283) (leaf 133602810945699)))) (.fork (.fork (leaf 133602810945683) (leaf 133603213598867)) (.fork (leaf 1482805) (.fork (leaf 103916265447603) (leaf 101716973740181))))) (.fork (.fork (.fork (leaf 103916265447589) (leaf 103916265447573)) (.fork (leaf 101716973625493) (.fork (leaf 103915996881045) (leaf 6936804533563976614036)))) (.fork (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)) (.fork (leaf 9002839869819446395028) (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334))) (.fork (.fork (leaf 93696104730988573316399126) (leaf 101716973658265)) (.fork (leaf 136901614280873) (.fork (leaf 136901614280857) (leaf 1531963))))) (.fork (.fork (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770)) (.fork (leaf 94905178124558541550665754) (.fork (leaf 94905178124558541550600218) (leaf 94905178124557991190806554)))) (.fork (.fork (leaf 105016045559979) (leaf 103916399583387)) (.fork (leaf 105015911211163) (.fork (leaf 102816351084699) (leaf 138001260044443)))))) (.fork (.fork (.fork (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)) (.fork (leaf 9224218816401005428890) (.fork (leaf 9224227823600260169882) (leaf 1548349)))) (.fork (.fork (leaf 35738222026797) (leaf 35738222026781)) (.fork (leaf 68723839311931) (.fork (leaf 33539064438813) (leaf 68723570860077))))) (.fork (.fork (.fork (leaf 68723570860061) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 103916399665325)))) (.fork (.fork (leaf 139100906021045) (leaf 139100906021037)) (.fork (leaf 139100905971885) (.fork (leaf 9298023808194401632412) (leaf 1564735)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 35738356244535) (leaf 35738356244527)) (.fork (leaf 35738356244511) (leaf 69823350956091))) (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))))) (.fork (.fork (.fork (leaf 69823350956063) (leaf 34638576148527)) (.fork (leaf 34638576148511) (.fork (leaf 69823216705591) (leaf 34638576082975)))) (.fork (.fork (leaf 69823216705567) (leaf 34638307647519)) (.fork (leaf 69823216672799) (.fork (leaf 69823216607263) (leaf 105015911243935)))))) (.fork (.fork (.fork (.fork (leaf 140200551866543) (leaf 140200551866527)) (.fork (leaf 140200551768223) (.fork (leaf 7084410014100092207262) (leaf 9371810785588751548590)))) (.fork (.fork (leaf 9371810785588751548574) (leaf 9371810785588483047582)) (.fork (leaf 35738221944865) (.fork (leaf 70922862567473) (leaf 96716463925156082222497824))))) (.fork (.fork (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696)) (.fork (leaf 96718788228421268288176160) (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)))) (.fork (.fork (leaf 1613893) (leaf 55531042054213)) (.fork (leaf 55531042086981) (.fork (leaf 55530505150469) (leaf 55531042021381)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 97926090784102505085681668) (leaf 117111747322053)) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (.fork (leaf 125908377247941) (leaf 125908377182341)) (.fork (leaf 8412670172896167502018) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268))))) (.fork (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 6912811079) (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)))) (.fork (.fork (leaf 14430052551) (leaf 15503794375)) (.fork (leaf 13490512007) (.fork (leaf 14430101703) (leaf 15503843527)))))) (.fork (.fork (.fork (.fork (leaf 15503909063) (leaf 14430036103)) (.fork (leaf 15503777927) (.fork (leaf 69521130762156212991049862) (leaf 1646665)))) (.fork (.fork (leaf 40136939708425) (leaf 48933703852103)) (.fork (leaf 44535120453641) (.fork (leaf 114912455614661) (leaf 119310502125765))))) (.fork (.fork (.fork (leaf 128106595147973) (leaf 119311039013063)) (.fork (leaf 128107132035271) (.fork (leaf 114912455614601) (leaf 128107668906183)))) (.fork (.fork (leaf 128106595147913) (leaf 74)) (.fork (leaf 202) (.fork (leaf 6107537483) (leaf 817072465783336024931681452042)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 13893214411) (leaf 14698520779)) (.fork (leaf 15772262603) (leaf 13758980235))) (.fork (.fork (leaf 14698537163) (leaf 15772377291)) (.fork (leaf 14698504331) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))))) (.fork (.fork (.fork (leaf 1679437) (leaf 51132727140427)) (.fork (leaf 51132458688581) (.fork (leaf 59929625469003) (leaf 51132458688525)))) (.fork (.fork (leaf 100344827939109294114897932) (leaf 114912724082885)) (.fork (leaf 121510062301387) (.fork (leaf 130306155323595) (leaf 114912724082829)))))) (.fork (.fork (.fork (.fork (leaf 121509793849541) (leaf 130305886871749)) (.fork (leaf 112713566560397) (.fork (leaf 130306960629963) (leaf 121509793849485)))) (.fork (.fork (leaf 130305886871693) (leaf 1695823)) (.fork (leaf 44535523139655) (.fork (leaf 52232104534087) (leaf 61028197556295))))) (.fork (.fork (.fork (leaf 43435743043599) (leaf 114912858300615)) (.fork (leaf 122609439695047) (.fork (leaf 131405532717255) (leaf 113813078204559)))) (.fork (.fork (leaf 1712209) (leaf 62128917192781)) (.fork (leaf 62128917192777) (.fork (leaf 62127843385361) (leaf 62128917192721)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 101553310987325458780586000) (leaf 123709085556937)) (.fork (leaf 132506252353741) (leaf 123709085556881))) (.fork (.fork (leaf 132505178579089) (leaf 132506252353737)) (.fork (leaf 123709085524113) (.fork (leaf 132505178546321) (leaf 132506252353681))))) (.fork (.fork (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360)) (.fork (leaf 8855378520966094717072) (.fork (leaf 1728595) (leaf 63227757764691)))) (.fork (.fork (leaf 63228026200147) (leaf 63227623530515)) (.fork (leaf 133605092925651) (.fork (leaf 133605361361107) (leaf 133604958691475)))))) (.fork (.fork (.fork (.fork (leaf 133605361377491) (leaf 133605092909203)) (.fork (leaf 133605361344659) (.fork (leaf 8043744303020015894674) (leaf 1744981)))) (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))))) (.fork (.fork (.fork (leaf 121510599237843) (leaf 121510330785989)) (.fork (leaf 121510599237829) (.fork (leaf 121510330671253) (leaf 9003002018649834406084)))) (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1761367) (leaf 52232775721031)) (.fork (leaf 52232641372183) (leaf 119311441748167))) (.fork (.fork (leaf 122610110881991) (leaf 135804250415303)) (.fork (leaf 119311441649815) (.fork (leaf 122609976631495) (leaf 118211661586583))))) (.fork (.fork (.fork (leaf 122609976533143) (leaf 135804116066455)) (.fork (leaf 9076798002144061571222) (.fork (leaf 1777753) (leaf 53332287348821)))) (.fork (.fork (leaf 48934106603545) (leaf 53332287332425)) (.fork (leaf 53332287332377) (.fork (leaf 48933972287513) (leaf 53332287234073)))))) (.fork (.fork (.fork (.fork (leaf 103972048137830297584173128) (leaf 123709622509781)) (.fork (leaf 136903762043093) (.fork (leaf 136904298930391) (leaf 123709622509721)))) (.fork (.fork (leaf 136903762043033) (leaf 123709622493385)) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026697))))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 136904298930377)) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345)))) (.fork (.fork (leaf 8265118743802991411352) (leaf 1794139)) (.fork (leaf 52233044189259) (.fork (leaf 51133398212635) (leaf 104576584825608357357961242)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122610379350219) (leaf 121510733439179)) (.fork (leaf 138003542139083) (leaf 121510733373595))) (.fork (.fork (leaf 122610245066955) (leaf 122610245001371)) (.fork (leaf 120410684874907) (.fork (leaf 138003407790235) (leaf 9224371956933029675162))))) (.fork (.fork (.fork (leaf 1810525) (leaf 68725987057755)) (.fork (leaf 53332555816989) (.fork (leaf 68725718605909) (leaf 51133398294557)))) (.fork (.fork (leaf 68725718605853) (leaf 68725987057749)) (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301)))))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 68725718556749)) (.fork (leaf 51132995575837) (leaf 68725718556701))) (.fork (.fork (leaf 68725718491165) (leaf 105181121531399715726983244)) (.fork (leaf 123709890978005) (.fork (leaf 139103322218715) (leaf 139103053766869))))) (.fork (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 139103322218701) (.fork (leaf 139103053717709) (leaf 9298167940976811344076)))) (.fork (.fork (leaf 8265136760400524181660) (leaf 9298167940976811278492)) (.fork (leaf 9298154428528259072156) (.fork (leaf 1826911) (leaf 69825498701915)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53332690034719) (leaf 69825498701911)) (.fork (leaf 69825498701855) (leaf 69825364451359))) (.fork (.fork (leaf 69825364418591) (leaf 105785658228184424664186958)) (.fork (leaf 123710025195735) (.fork (leaf 140202833862875) (leaf 123710025195679))))) (.fork (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862815) (.fork (leaf 140202699612375) (leaf 8265145767599913156766)))) (.fork (.fork (leaf 9371950412022486253726) (leaf 1843297)) (.fork (leaf 53332690051161) (.fork (leaf 53332690018385) (leaf 53332555800657)))))) (.fork (.fork (.fork (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)))) (.fork (.fork (leaf 123710025212121) (leaf 123710025212113)) (.fork (leaf 123710025212065) (.fork (leaf 123710025179345) (leaf 123709890961617))))) (.fork (.fork (.fork (leaf 123709890896033) (leaf 9445746397716005191888)) (.fork (leaf 8302034753247350751392) (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304)))) (.fork (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072)) (.fork (leaf 63228831637603) (.fork (leaf 63229100073059) (leaf 63228697403427)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606435250403))) (.fork (.fork (leaf 133606166782115) (leaf 133606435217571)) (.fork (leaf 8634112179769926238370) (.fork (leaf 1876069) (leaf 59930162274341))))) (.fork (.fork (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852)))) (.fork (.fork (leaf 130307766132963) (leaf 128108474425509)) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 130307766132901)))))) (.fork (.fork (.fork (.fork (leaf 128108474179749) (leaf 130307497435301)) (.fork (leaf 9003074085041039229124) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)))) (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (.fork (leaf 61029942616135) (leaf 61029808136231))))) (.fork (.fork (.fork (leaf 108203214782563847118798886) (leaf 128108608643271)) (.fork (leaf 131407277777095) (.fork (leaf 135805324288199) (leaf 128108608413863)))) (.fork (.fork (leaf 131407143526599) (leaf 127008828350631)) (.fork (leaf 135805726941383) (.fork (leaf 131407143297191) (leaf 135805189808295)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 62129454243941) (leaf 57731273498665))) (.fork (.fork (leaf 62129454243881) (leaf 62129454227529)) (.fork (leaf 62129454227497) (.fork (leaf 57731139051561) (leaf 62129453998121))))) (.fork (.fork (.fork (leaf 132506789404901) (leaf 136904835916005)) (.fork (leaf 136905372803303) (.fork (leaf 132506789404841) (leaf 136904835915945)))) (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 136905372803273)))))) (.fork (.fork (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (.fork (leaf 9150666052579048063144) (leaf 8855486620552901755048)))) (.fork (.fork (leaf 9150634525732254580904) (leaf 9150666052578913616040)) (.fork (leaf 1925227) (.fork (leaf 61030211084363) (leaf 59930564976683))))) (.fork (.fork (.fork (leaf 61030076604459) (leaf 109412288176133265261609002)) (.fork (leaf 131407546245323) (.fork (leaf 130307900334283) (leaf 130307900137643)))) (.fork (.fork (leaf 131407411962059) (leaf 138004750229707)) (.fork (leaf 131407411765419) (.fork (leaf 129207851638955) (leaf 138004481532075)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 62129722712165) (leaf 68727060930667))) (.fork (.fork (leaf 62129722712109) (leaf 68726792478821)) (.fork (leaf 59930565189677) (.fork (leaf 68726792478765) (leaf 68727060930661))))) (.fork (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349)))) (.fork (.fork (leaf 68726792429645) (leaf 68726792429613)) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 132507057873125)))))) (.fork (.fork (.fork (.fork (leaf 139104396091627) (leaf 132507057873069)) (.fork (leaf 139104127639781) (leaf 130307900350637))) (.fork (.fork (leaf 139104127639725) (leaf 139104396091621)) (.fork (leaf 132507057823949) (.fork (leaf 132507057823917) (leaf 139104396091597))))) (.fork (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127590605) (.fork (leaf 139104127590573) (leaf 130307497500845)))) (.fork (.fork (leaf 139104127393965) (leaf 9298240007368016167116)) (.fork (leaf 9298240007368016167084) (.fork (leaf 8855504637150434525356) (leaf 9298226494919463764140)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9298240007367613317292) (leaf 1957999)) (.fork (leaf 69826572574827) (leaf 62129856929839))) (.fork (.fork (leaf 69826572574823) (leaf 62129856897071)) (.fork (leaf 69826572574767) (.fork (leaf 110621361578709332567834702) (leaf 110620845065368920025317422))))) (.fork (.fork (.fork (leaf 110621361574202983892762670) (leaf 132507192090855)) (.fork (leaf 140203907735787) (.fork (leaf 132507192090799) (leaf 140203907735783)))) (.fork (.fork (leaf 132507192058031) (leaf 140203907735727)) (.fork (leaf 140203773485287) (.fork (leaf 131407411994799) (leaf 140203773485231)))))) (.fork (.fork (.fork (.fork (leaf 140203773452463) (leaf 9372026984762366017742)) (.fork (leaf 8855513644349823500462) (.fork (leaf 9372026984762097385646) (leaf 9372022478413690945710)))) (.fork (.fork (leaf 1974385) (leaf 62129722695729)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336))))) (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 132507192107241) (.fork (leaf 132507192074449) (leaf 132507192074417)))) (.fork (.fork (leaf 132507057856721) (leaf 132507057856689)) (.fork (leaf 132507057660081) (.fork (leaf 132506789224625) (leaf 9445818464107210014928)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9445818464107210014896) (leaf 9445818464107209818288)) (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056))) (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (.fork (leaf 8255348851) (leaf 7852679267))))) (.fork (.fork (.fork (leaf 7852679251) (leaf 7852679219)) (.fork (leaf 8255365235) (.fork (leaf 7986896995) (leaf 7986896979)))) (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (.fork (leaf 8255332403) (leaf 7718330451)))))) (.fork (.fork (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 16577896691) (.fork (leaf 16846332147) (leaf 16443662563)))) (.fork (.fork (leaf 16443662547) (leaf 16443662515)) (.fork (leaf 16846348531) (.fork (leaf 16577880291) (leaf 16577880275))))) (.fork (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (.fork (leaf 16846315699) (leaf 16309313747)))) (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (.fork (leaf 2007157) (leaf 68727329415269)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727329415253) (leaf 64329148571733)) (.fork (leaf 139104933028083) (leaf 136905641320677))) (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576229) (.fork (leaf 139104664576213) (leaf 139104664576181))))) (.fork (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (.fork (leaf 2023543) (leaf 69826975260775)))) (.fork (.fork (leaf 69826975260759) (leaf 69826975260727)) (.fork (leaf 65428660215863) (.fork (leaf 65428660084791) (leaf 140204444672243)))))) (.fork (.fork (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 140204310421735) (.fork (leaf 140204310421719) (leaf 136905775456441)))) (.fork (.fork (leaf 136905775325369) (leaf 136904835801273)) (.fork (leaf 9445854497302812360920) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816))))) (.fork (.fork (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)) (.fork (leaf 9445854496202495295672) (.fork (leaf 2056315) (leaf 69827377979507)))) (.fork (.fork (leaf 68727732068411) (leaf 69827243696235)) (.fork (leaf 69827243696219) (.fork (leaf 69827243696187) (leaf 67627683504187)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 67627683373115) (leaf 140204713140467)) (.fork (leaf 139105067229419) (leaf 139105067229403))) (.fork (.fork (leaf 139105067229371) (leaf 140204578857195)) (.fork (leaf 140204578857179) (.fork (leaf 140204578857147) (leaf 138005018665147))))) (.fork (.fork (.fork (leaf 138005018534075) (leaf 2072701)) (.fork (leaf 114852675792889672658419804) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)))) (.fork (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067049149) (leaf 9445872513900345131228)))))) (.fork (.fork (.fork (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124)) (.fork (leaf 9445872513899808129212) (leaf 9335178535360133824700))) (.fork (.fork (leaf 9445872510601273245884) (leaf 2089087)) (.fork (leaf 115457138711704186634747966) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))))) (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718)) (.fork (leaf 140203773386943) (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302)))) (.fork (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)) (.fork (leaf 9445881518900173848766) (.fork (leaf 9408965512754617893054) (leaf 70927023841393)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70927023841377) (leaf 70927023841345)) (.fork (leaf 70927023743073) (leaf 70927023743041))) (.fork (.fork (leaf 70927023611969) (leaf 70926889525345)) (.fork (leaf 70926889525313) (.fork (leaf 70926889394241) (leaf 70926084087873))))) (.fork (.fork (.fork (leaf 3195139) (leaf 3219847)) (.fork (leaf 3227907) (.fork (leaf 3252619) (leaf 3260675)))) (.fork (.fork (leaf 3285391) (leaf 3326211)) (.fork (leaf 3350935) (.fork (leaf 3416479) (leaf 3482023)))))) (.fork (.fork (.fork (.fork (leaf 3514795) (leaf 3547567)) (.fork (leaf 3383707) (.fork (leaf 3293449) (leaf 3195149)))) (.fork (.fork (leaf 3326221) (leaf 3211535)) (.fork (leaf 3293455) (.fork (leaf 3326223) (leaf 3457297))))) (.fork (.fork (.fork (leaf 3358995) (leaf 3490067)) (.fork (leaf 3277077) (.fork (leaf 3375385) (leaf 3408153)))) (.fork (.fork (leaf 3424537) (leaf 3490073)) (.fork (leaf 3375389) (.fork (leaf 3391773) (leaf 3440925)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3490077) (leaf 3359007)) (.fork (leaf 3408159) (leaf 3440927))) (.fork (.fork (leaf 3490079) (leaf 3522847)) (.fork (leaf 3391779) (.fork (leaf 3211559) (leaf 3227943))))) (.fork (.fork (.fork (leaf 3326247) (leaf 3375401)) (.fork (leaf 3424553) (.fork (leaf 3522857) (leaf 3195179)))) (.fork (.fork (leaf 3244331) (leaf 3309867)) (.fork (leaf 3326251) (.fork (leaf 3375405) (leaf 3391789)))))) (.fork (.fork (.fork (.fork (leaf 3440941) (leaf 3522861)) (.fork (leaf 3359023) (.fork (leaf 3408175) (leaf 3457327)))) (.fork (.fork (leaf 3359031) (leaf 3408183)) (.fork (leaf 3424567) (.fork (leaf 3473719) (leaf 3506487))))) (.fork (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3440955) (.fork (leaf 3506491) (leaf 3522875)))) (.fork (.fork (leaf 3350935) (leaf 3375425)) (.fork (leaf 3408193) (.fork (leaf 3440961) (leaf 3473729)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3506497) (leaf 3522881)) (.fork (leaf 3547567) (leaf 3195205))) (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3260743) (.fork (leaf 3195211) (leaf 3244363))))) (.fork (.fork (.fork (leaf 3260747) (leaf 3342667)) (.fork (leaf 3457357) (.fork (leaf 3211601) (leaf 3391829)))) (.fork (.fork (leaf 3424597) (leaf 3227993)) (.fork (leaf 3277145) (.fork (leaf 3539291) (leaf 3277149)))))) (.fork (.fork (.fork (.fork (leaf 3211615) (leaf 3318163)) (.fork (leaf 3342687) (.fork (leaf 3375457) (leaf 3408225)))) (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3539297) (.fork (leaf 3391845) (leaf 3424613))))) (.fork (.fork (.fork (leaf 3539301) (leaf 3424615)) (.fork (leaf 3539303) (.fork (leaf 3457387) (leaf 3211631)))) (.fork (.fork (leaf 3244399) (leaf 3285391)) (.fork (leaf 3309935) (.fork (leaf 3375473) (leaf 3441009)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3506545) (leaf 3252619))) (.fork (.fork (leaf 3449251) (leaf 3219847)) (.fork (leaf 3375485) (.fork (leaf 3391869) (leaf 3416479))))) (.fork (.fork (.fork (leaf 3441021) (leaf 3506557)) (.fork (leaf 3539325) (.fork (leaf 3359103) (leaf 3383707)))) (.fork (.fork (leaf 3408255) (leaf 3441023)) (.fork (leaf 3506559) (.fork (leaf 3539327) (leaf 67)))))) (.fork (.fork (.fork (.fork (leaf 195) (leaf 1138695)) (.fork (leaf 1105931) (.fork (leaf 9664782352) (leaf 10200743943)))) (.fork (.fork (leaf 10201653272) (leaf 11543085063)) (.fork (leaf 11543830572) (.fork (leaf 11678048302) (leaf 12214255623))))) (.fork (.fork (.fork (leaf 12214919222) (leaf 1695751)) (.fork (leaf 1105999) (.fork (leaf 1695879) (leaf 14228185172)))) (.fork (.fork (leaf 15033171975) (leaf 15033491552)) (.fork (leaf 15301927012) (.fork (leaf 16107233392) (leaf 16643981319)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16644104312) (leaf 16912449543)) (.fork (leaf 16912539772) (leaf 17046683655))) (.fork (.fork (leaf 17046757502) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 10200743947) (leaf 10201686040))))) (.fork (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12214255627)))) (.fork (.fork (leaf 12214951990) (leaf 1695755)) (.fork (leaf 1138767) (.fork (leaf 1695883) (leaf 14227767307)))))) (.fork (.fork (.fork (.fork (leaf 14228217940) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 15301959780) (leaf 16107044875)))) (.fork (.fork (leaf 16107266160) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 16912449547) (leaf 16912572540))))) (.fork (.fork (.fork (leaf 17046683659) (leaf 17046790270)) (.fork (leaf 83572547584016) (.fork (leaf 95667175669776) (leaf 100065222246416)))) (.fork (.fork (leaf 13892714512) (leaf 116557896908816)) (.fork (leaf 123154966773776) (.fork (leaf 125353990062096) (leaf 136349106503696)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 138548129792016) (leaf 139647641436176)) (.fork (leaf 94568200896536) (leaf 95667712540696))) (.fork (.fork (leaf 100065759117336) (leaf 10201194520)) (.fork (leaf 13892780056) (.fork (leaf 116558433779736) (leaf 123155503644696))))) (.fork (.fork (.fork (leaf 125354526933016) (leaf 131951596797976)) (.fork (leaf 136349643374616) (.fork (leaf 138548666662936) (leaf 139648178307096)))) (.fork (.fork (leaf 95669054717996) (leaf 100067101294636)) (.fork (leaf 11543371820) (.fork (leaf 13892943916) (leaf 116559775957036)))))) (.fork (.fork (.fork (.fork (leaf 123156845821996) (leaf 125355869110316)) (.fork (leaf 131952938975276) (.fork (leaf 136350985551916) (leaf 138550008840236)))) (.fork (.fork (leaf 139649520484396) (leaf 100067235512366)) (.fork (leaf 11677589550) (.fork (leaf 13892960302) (leaf 116559910174766))))) (.fork (.fork (.fork (leaf 123156980039726) (leaf 125356003328046)) (.fork (leaf 131953073193006) (.fork (leaf 136351119769646) (leaf 138550143057966)))) (.fork (.fork (leaf 139649654702126) (leaf 12214460470)) (.fork (leaf 13893025846) (.fork (leaf 116560447045686) (leaf 123157516910646)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125356540198966) (leaf 131953610063926)) (.fork (leaf 136351656640566) (leaf 138550679928886))) (.fork (.fork (leaf 139650191573046) (leaf 14228774996)) (.fork (leaf 15033172047) (.fork (leaf 15034081376) (leaf 15301640271))))) (.fork (.fork (.fork (leaf 15302516836) (leaf 16107044943)) (.fork (leaf 16107823216) (.fork (leaf 16643981391) (leaf 16644694136)))) (.fork (.fork (leaf 16912449615) (leaf 16913129596)) (.fork (leaf 17046683727) (.fork (leaf 17047347326) (leaf 123159530176596)))))) (.fork (.fork (.fork (.fork (leaf 125358553464916) (leaf 131955623329876)) (.fork (leaf 136353669906516) (.fork (leaf 138552693194836) (leaf 139652204838996)))) (.fork (.fork (leaf 125359358771296) (leaf 131956428636256)) (.fork (leaf 136354475212896) (.fork (leaf 138553498501216) (leaf 139653010145376))))) (.fork (.fork (.fork (leaf 131956697071716) (leaf 136354743648356)) (.fork (leaf 138553766936676) (.fork (leaf 139653278580836) (leaf 136355548954736)))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 9] (by decide)),⟨(m.upC 1 0 [0, 3, 17] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 33] (by decide)),⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 0 [1, 7, 19] (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [1, 19, 35] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [7, 19, 35] (by decide)),⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 19] (by decide)),⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)),(m.sepC 4 (by decide))⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩⟩,⟨⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 21] (by decide))⟩,⟨(m.upC 5 0 [7, 13, 21] (by decide)),⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [1, 13, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [1, 21, 37] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩,⟨(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)),⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 21, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),⟨(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),⟨(m.sepC 7 (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.upC 7 1 [5, 3, 23] (by decide)),⟨(m.upC 7 1 [3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩,⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 1 [9, 0, 24] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),⟨(m.upC 8 1 [10, 0, 24] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 1] (by decide)),⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 1, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [13, 1, 41] (by decide)),(m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.upC 10 0 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 0 [11, 14, 26] (by decide)),⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 0 [8, 14, 26] (by decide)),(m.upC 10 0 [14, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)),(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 14, 2, 26, 42] (by decide)),⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩,⟨⟨(m.upC 11 0 [10, 9, 43] (by decide)),(m.upC 11 0 [10, 3, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 3] (by decide)),⟨(m.upC 11 1 [10, 9, 43] (by decide)),(m.upC 11 1 [10, 15, 27] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 1 [10, 3, 27] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 27, 43] (by decide)),⟨(m.upC 11 1 [9, 15, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [13, 14, 8] (by decide)),⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 14, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩,⟨(m.upC 12 0 [14, 8, 28] (by decide)),⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [8, 28, 44] (by decide)),⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩,⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.upC 13 0 [12, 15, 5] (by decide))⟩⟩,⟨⟨(m.upC 13 0 [12, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 10] (by decide))⟩,⟨(m.upC 14 0 [15, 12, 46] (by decide)),⟨(m.upC 14 0 [12, 10, 6] (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩⟩⟩,⟨⟨(m.upC 14 0 [10, 6, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 14 1 [15, 12, 30] (by decide)),(m.upC 14 1 [15, 12, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [12, 30, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),⟨(m.upC 15 0 [14, 13, 11] (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 31] (by decide)),⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 47] (by decide)),⟨(m.upC 15 0 [13, 7, 31] (by decide)),(m.upC 15 0 [13, 7, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [13, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [11, 31, 47] (by decide)),⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩,⟨(m.lowC 15 1 [14, 13, 11, 7, 31] (by decide)),⟨(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩⟩⟩,⟨⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 0 [18, 20, 0] (by decide)),⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [20, 24, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩⟩,⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 19, 21] (by decide)),⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [19, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 25] (by decide)),⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 1] (by decide)),⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.upC 18 0 [19, 16, 26] (by decide)),⟨(m.upC 18 0 [19, 22, 26] (by decide)),(m.upC 18 0 [19, 26, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 0 [16, 22, 26] (by decide)),(m.upC 18 0 [16, 26, 50] (by decide))⟩,⟨(m.upC 18 0 [22, 26, 50] (by decide)),⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),(m.upC 18 1 [16, 22, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)),(m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))⟩,⟨(m.sepC 19 (by decide)),⟨(m.upC 19 0 [18, 17, 51] (by decide)),(m.upC 19 0 [18, 23, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 19 0 [17, 23, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [22, 28, 52] (by decide)),⟨(m.upC 20 0 [16, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 52] (by decide)),⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩,⟨(m.upC 20 1 [22, 28, 52] (by decide)),⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩,⟨(m.sepC 21 (by decide)),⟨(m.upC 21 0 [20, 17, 5] (by decide)),(m.upC 21 0 [20, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 23, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [20, 29, 53] (by decide)),(m.upC 21 1 [20, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [23, 17, 29] (by decide)),⟨(m.upC 21 1 [23, 17, 5] (by decide)),(m.upC 21 1 [23, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 20, 18] (by decide))⟩⟩,⟨⟨(m.upC 22 0 [23, 20, 54] (by decide)),(m.upC 22 0 [23, 18, 54] (by decide))⟩,⟨(m.upC 22 0 [20, 18, 6] (by decide)),⟨(m.upC 22 0 [20, 18, 54] (by decide)),(m.upC 22 0 [20, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 1 [23, 20, 30] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 18, 30] (by decide)),⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [20, 30, 6] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 22 1 [20, 30, 54] (by decide)),(m.upC 22 1 [20, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 31] (by decide)),⟨(m.upC 23 0 [22, 19, 7] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 31] (by decide)),⟨(m.upC 23 0 [21, 19, 7] (by decide)),(m.upC 23 0 [21, 19, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 0 [21, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [19, 31, 7] (by decide)),(m.upC 23 0 [19, 31, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [19, 7, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 19] (by decide)),⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 7] (by decide)),⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩⟩⟩,⟨⟨(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide)),(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))⟩,⟨(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide)),⟨(m.sepC 24 (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 0 [26, 8, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩,⟨(m.sepC 25 (by decide)),⟨(m.upC 25 1 [24, 27, 29] (by decide)),(m.upC 25 1 [24, 27, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 25 1 [27, 29, 17] (by decide)),(m.upC 25 1 [27, 29, 9] (by decide))⟩,⟨(m.upC 25 1 [27, 17, 9] (by decide)),⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 59] (by decide)),⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨(m.upC 28 1 [29, 30, 20] (by decide)),(m.upC 28 1 [29, 20, 12] (by decide))⟩,⟨(m.upC 28 1 [30, 20, 12] (by decide)),⟨(m.upC 28 1 [24, 20, 12] (by decide)),(m.upC 28 1 [20, 12, 60] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [28, 31, 21] (by decide)),(m.upC 29 0 [28, 31, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 31, 61] (by decide)),⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.upC 29 0 [31, 21, 13] (by decide))⟩,⟨(m.upC 29 0 [31, 21, 61] (by decide)),⟨(m.upC 29 0 [31, 13, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [28, 21, 61] (by decide))⟩,⟨(m.upC 29 1 [25, 21, 61] (by decide)),⟨(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [31, 28, 26] (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩,⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 26, 22] (by decide)),(m.upC 30 0 [31, 26, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 26, 62] (by decide)),⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 26, 22] (by decide))⟩,⟨(m.upC 30 0 [28, 26, 14] (by decide)),⟨(m.upC 30 0 [28, 26, 62] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [26, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [26, 14, 62] (by decide)),⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [22, 14, 62] (by decide)),⟨(m.lowC 30 1 [31, 28, 26, 22, 14] (by decide)),(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))⟩⟩⟩,⟨⟨(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide)),(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))⟩,⟨(m.upC 31 0 [29, 23, 15] (by decide)),⟨(m.upC 31 0 [29, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩⟩,⟨⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),⟨(m.upC 33 0 [37, 49, 1] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [35, 50] (by decide)),⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩,⟨(m.upC 34 1 [35, 2] (by decide)),⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 3] (by decide)),(m.upC 35 0 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 3] (by decide)),⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 51] (by decide)),⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),⟨(m.upC 36 0 [37, 44] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [38, 44] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 45] (by decide)),⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩⟩⟩,⟨⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 45] (by decide)),⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 5] (by decide)),⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.sepC 38 (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 46] (by decide)),⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩⟩⟩,⟨⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [35, 47, 55] (by decide)),⟨(m.upC 39 0 [35, 55, 7] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 7] (by decide)),⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),⟨(m.sepC 40 (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 41 1 [40, 43, 45] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩,⟨(m.upC 41 1 [43, 45, 33] (by decide)),⟨(m.upC 41 1 [45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 11] (by decide)),(m.upC 43 0 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),⟨(m.upC 43 0 [41, 35, 11] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 59] (by decide)),⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 11] (by decide)),⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.sepC 44 (by decide))⟩,⟨(m.upC 44 0 [45, 46, 36] (by decide)),⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 60] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [40, 36, 12] (by decide)),⟨(m.upC 44 1 [36, 60, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 47, 13] (by decide)),⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 13] (by decide)),⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 41] (by decide)),⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 61] (by decide)),⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)),⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 42] (by decide)),⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 62, 14] (by decide)),⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩,⟨⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩,⟨(m.upC 47 0 [46, 45, 43] (by decide)),⟨(m.upC 47 0 [46, 43, 39] (by decide)),(m.upC 47 0 [45, 43, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.upC 47 1 [46, 45, 43] (by decide)),(m.upC 47 1 [46, 45, 39] (by decide))⟩,⟨(m.upC 47 1 [46, 45, 15] (by decide)),⟨(m.upC 47 1 [46, 43, 39] (by decide)),(m.upC 47 1 [45, 43, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 1 [45, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 48 0 [49, 50, 56] (by decide)),⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),⟨(m.sepC 49 (by decide)),(m.upC 49 0 [53, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 49 1 [48, 51, 53] (by decide)),(m.upC 49 1 [48, 51, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 53, 33] (by decide)),⟨(m.upC 49 1 [48, 53, 17] (by decide)),(m.upC 49 1 [51, 53, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 49 1 [51, 33, 17] (by decide)),(m.upC 49 1 [53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [48, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [54, 58, 34] (by decide)),⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 55] (by decide)),(m.upC 51 0 [50, 49, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 55, 19] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 19] (by decide)),⟨(m.upC 51 0 [49, 35, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 59] (by decide)),⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [59, 35, 19] (by decide)),⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩,⟨(m.sepC 52 (by decide)),⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 60, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 49] (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 21] (by decide)),⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 37] (by decide)),⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 37, 21] (by decide)),⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 0 [55, 62, 22] (by decide)),⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 50] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 62] (by decide)),⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 50, 62] (by decide)),⟨(m.upC 54 1 [52, 50, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩,⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [53, 51, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 51] (by decide)),⟨(m.upC 55 1 [54, 51, 39] (by decide)),(m.upC 55 1 [54, 51, 23] (by decide))⟩⟩⟩,⟨⟨(m.upC 55 1 [53, 51, 39] (by decide)),(m.upC 55 1 [53, 51, 23] (by decide))⟩,⟨(m.upC 55 1 [53, 39, 23] (by decide)),⟨(m.upC 55 1 [51, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),⟨(m.sepC 58 (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 0 [56, 50, 26] (by decide)),⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 50] (by decide)),⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 59 1 [58, 51, 27] (by decide))⟩⟩⟩,⟨⟨(m.upC 59 1 [58, 43, 27] (by decide)),(m.upC 59 1 [51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 44] (by decide)),⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),⟨(m.upC 61 1 [60, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 62 1 [54, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 31] (by decide)),⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩⟩⟩,⟨⟨(m.conC 3 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),⟨(m.conC 7 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.conC 6 (by decide)),⟨(m.bitC 3 4 (by decide)),(m.bitC 5 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 5 5 (by decide)),(m.bitC 6 1 (by decide))⟩,⟨(m.bitC 6 4 (by decide)),⟨(m.bitC 6 5 (by decide)),(m.bitC 7 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 8 0 (by decide)),(m.bitC 8 4 (by decide))⟩,⟨(m.bitC 9 3 (by decide)),⟨(m.bitC 11 0 (by decide)),(m.bitC 11 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 13 0 (by decide)),⟨(m.bitC 13 1 (by decide)),(m.bitC 13 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 13 4 (by decide)),(m.bitC 14 0 (by decide))⟩,⟨(m.bitC 14 1 (by decide)),(m.bitC 14 2 (by decide))⟩⟩,⟨⟨(m.bitC 14 4 (by decide)),(m.bitC 14 5 (by decide))⟩,⟨(m.bitC 16 1 (by decide)),⟨(m.bitC 18 1 (by decide)),(m.bitC 18 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 18 5 (by decide)),(m.bitC 19 0 (by decide))⟩,⟨(m.bitC 19 2 (by decide)),⟨(m.bitC 19 5 (by decide)),(m.bitC 20 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 20 2 (by decide)),(m.bitC 20 4 (by decide))⟩,⟨(m.bitC 20 5 (by decide)),⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 21 2 (by decide)),(m.bitC 21 5 (by decide))⟩,⟨(m.bitC 22 0 (by decide)),⟨(m.bitC 22 1 (by decide)),(m.bitC 22 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩,⟨(m.bitC 26 2 (by decide)),⟨(m.bitC 26 3 (by decide)),(m.bitC 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩,⟨(m.bitC 28 2 (by decide)),⟨(m.bitC 28 4 (by decide)),(m.bitC 28 5 (by decide))⟩⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩,⟨(m.bitC 31 1 (by decide)),⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 33 1 (by decide))⟩⟩,⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 3 (by decide)),⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 36 3 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 37 3 (by decide)),⟨(m.bitC 39 1 (by decide)),(m.bitC 41 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 43 2 (by decide))⟩,⟨(m.bitC 43 3 (by decide)),⟨(m.bitC 44 5 (by decide)),(m.bitC 45 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 46 1 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 46 5 (by decide)),⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 47 5 (by decide)),⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 49 5 (by decide)),(m.bitC 50 2 (by decide))⟩,⟨(m.bitC 50 5 (by decide)),⟨(m.bitC 52 3 (by decide)),(m.bitC 54 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 54 2 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 54 4 (by decide)),⟨(m.bitC 55 0 (by decide)),(m.bitC 55 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 55 4 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 61 0 (by decide)),⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 4 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩⟩,⟨⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩,⟨(m.bitC 62 4 (by decide)),⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩,⟨(m.pairC 2 1 4 0 (by decide)),⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 21 0 (by decide))⟩,⟨(m.pairC 2 1 21 0 (by decide)),⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 26 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩,⟨(m.pairC 2 1 38 0 (by decide)),⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩,⟨(m.pairC 2 1 49 0 (by decide)),⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩,⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩,⟨(m.pairC 4 1 7 0 (by decide)),⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩,⟨(m.pairC 4 0 22 0 (by decide)),⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 26 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 26 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩,⟨(m.pairC 4 1 38 0 (by decide)),⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩,⟨(m.pairC 4 1 47 0 (by decide)),⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩,⟨(m.pairC 4 1 59 0 (by decide)),⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩,⟨(m.pairC 7 0 11 0 (by decide)),⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 26 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩,⟨(m.pairC 7 0 47 0 (by decide)),⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩,⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 26 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩,⟨(m.pairC 11 0 38 1 (by decide)),⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩,⟨(m.pairC 11 0 59 0 (by decide)),⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 21 0 22 0 (by decide)),(m.pairC 21 0 26 0 (by decide))⟩,⟨(m.pairC 21 0 38 0 (by decide)),⟨(m.pairC 21 0 38 1 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩,⟨(m.pairC 21 0 55 0 (by decide)),⟨(m.pairC 21 0 59 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩,⟨(m.pairC 22 0 38 0 (by decide)),⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩,⟨(m.pairC 22 0 55 0 (by decide)),⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 26 0 38 0 (by decide))⟩,⟨(m.pairC 26 0 38 1 (by decide)),⟨(m.pairC 26 0 41 0 (by decide)),(m.pairC 26 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 26 0 49 0 (by decide)),(m.pairC 26 0 55 0 (by decide))⟩,⟨(m.pairC 26 0 59 0 (by decide)),(m.pairC 26 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 62 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩,⟨(m.pairC 38 0 47 0 (by decide)),⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩,⟨(m.pairC 38 1 55 0 (by decide)),⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩,⟨(m.pairC 38 0 62 0 (by decide)),⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩,⟨(m.pairC 47 0 59 0 (by decide)),⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩,⟨(m.pairC 49 0 61 0 (by decide)),⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [9395408896,36243148801,37316890626,39464374275,43759341572,39464439813,43759407110,39464570887,43759538184,43759800329,28589718409227,46181904453644,81366276542477,46182978195470,81367350284303,81369497767952,151742536912913,310099059052562,327692318838803,362876690927636,433245435105301,433247582588950,433251877556247,59379265671194,332092513292315,340888606314524,393665164447773,464033908625438,340889143185439,393665701318688,464034445496353,393666775060514,464035519238179,85771840229412,94567933251621,94568470122534,367281180872743,376077273894952,376077810765865,393671070552106,499224186818603,27651248172,55572729902,57720213551,62015180848,53959954481,57720410162,62015377459,62015639604,57718050869,62013018166,160547220000824,195734815412281,178140479787066,459649822396475,477242008440892,512426380529725,477244156055614,512428528144447,459649820430400,512430675628097,512426378563650,24430153795,398961164933269543421546565,55572860998,58794086471,63089053768,55033827401,58794152010,63089512523,63086891084,34536232497912903700558,204530908565583,204529834561616,239718501879889,204529832726610,459650896138323,486040249208916,521224621297749,459650894303318,486039175204951,521223547293784,450852653797465,521227842523226,486039173369947,521223545458780,21745864798,25503961184,29798928482,21206896740,56109797478,59867893864,64162861162,55570829420,32174977212080062009453,208931102888046,208930563919983,477245766996080,490440443531377,543217001664626,477245765030003,490439906529396,472846644777077,490439904563318,543216462696567,208932176760952,204533591281785,490441517404282,486042933760123,552014168559740,486042931925117,490440980271230,490440978436223,481642737930368,552013629591681,34536448719079703908482,244119770468483,244119231500420,512434434576517,525629111111814,543221297156231,512434432610440,525628574109833,508035312357514,543222907768971,525628572143756,543220758188173,244120844341390,239722258862223,244120305373328,525630184984721,521231601340562,521231599505555,525629647851668,552019000922261,525629646016662,516831405510807,552017925083288,31947657369,33021399194,31410196635,31409672348,31408623773,33021464734,31947067551,31946543264,31945494689,33020809378,33020285091,33019236516,26577834149,26576785574,22281818279,66311590056,67385331881,65774129322,65773605035,65772556460,67385397421,66311000238,66310475951,66309427376,67384742065,67384217778,67383169203,60941766836,60940718261,56645750966,302267762492004626020765879,274909317206200,274909316681913,257312835670202,556419732115643,547622564827324,547622564303037,547622563254462,556418657849535,556418657325248,556418656276673,538822176313538,538822175264963,538817880297668,279307900653765,279307900129478,279307899080903,261711418069192,261707123101897,560817778692298,547623101763787,547623101239500,560817241297101,560817240772814,279309511921871,274910926442704,279308974526673,279308974002386,279308972953811,270508584964308,270504289997013,560818852565206,556420268658903,556420268134616,556420267086041,560818315170010,560818314645723,560818313597148,552017925607645,552013630640350,379611858025047785011482848,25962752060549764190518612958613730,25962752060549764298613802255945956,25962752060549764190503218990452966,33945864616760112255209,33946116849130403926252,35421892403824187412719,295012731564574974149791985,196734912055399041382967610202922291443,2525699939344351588941450088693,25962752021863400147132925538177270,25962752021863252519119547878772983,218841106616742743149580538,25962752079892577304352679485509884,309522645737434884140306685,295005647204103767823323392,25962752021863695240977312612389126,311907879299243541086212360,23909610725211147211017,2416152843,4026765581,6174249230,10469216527,36780085521,38390698259,40538181909,44833149207,3490025753,4026896667,7248122141,11543089439,37853958433,38390829347,41612054821,45907022119,129757137703208,120959969890601,129756063437098,129756062912811,411265941475628,398071264547117,398071264022830,411265403556143,391704363136410020340699440,33650680691584670011697,31289353326164871090482,33650536567599693697331,394124871286943072905269556,33945864629959086248245,191337842970934,200133935993143,186939257491768,472847183614265,481643276636474,468448598135099,481643813507388,472846644646205,481642737668414,226526510551359,235322603573568,222127925072193,508035851194690,516831944216899,516832481087813,508035312226630,516831405248839,25962752060549764190503219527389513,25962752060549764262585005237047627,2357267556681259372349974155596,229719520423821942130184525,2476167837747515523381427867982,110874169679,86178107728,26714110299565811962194,37635807919851809476948,379619974628471217820340566,257527913381994995692802394,276870726549865660946780515,3109892780192054758674024436132,20771693301654273346468647376982494,111411237343,111947911648,102821106145,110876398050,29856974723800339790458176694391267,461828554846805744978694629,473913975381508598435877350,2476177510334555939557612818919,494455678061052546466845161,2535607095586705494856107430378,23041778044314926414897535674814956,2367220645020199975997378335213,2060145022143449308805405741550,2476152119350389026202514690543,116243075569,301056917940763964056211955,3793203039553154290014651683316,291385511383846930658562550,36750364204313750999544,20771653705709708026163038458679801,19797493857452180194914308276294139,31288614639056880046589,3268312835528038054057002471935]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 46982847142118862266525076305948990044391023695597733859545143277830550763209337297786382863401048572735418905740131539664693954636399127618898767046091586674929346007766440430253791999361381528138732683487053207000953815702668764919018008524125539888823541460368380213619887910786533744892948558055116722362792156106428516630465497810964424265846647967486575708785175292499671635825242244054106808461825551558806857992235137552743058642653363271645204236764289957207778776605815281207197242743624705242658878344512956418112786107487220590410593231663287283003578274147107462065309916581596369181292482253368379063614954383060730619205780096254801255398362153046422843431682082694093759446310578807981316128856226482918200821085426406236567206265833231984203938917609462229933906974664092579304101323790981925627437651614054692688855229935543475340681996945517237657847187189956369568688353774719691428318607022437346281605159508798151725781523045450220423584818150597926850619226687771610553909942850101113301471956871260811584914996119572069265513917125489269794533363495042555895617033999508291798929407831245377581786889099053878525884886023894110359259128252170279440646589942838760453786934898348721836025072145284054085841514635266868599803200841057759632652994478394102516731886228357617216270422207801512138602133222876199657075911274772274211237962802691378749430038409319566206069570898378323687482961325435709061293283358633894879426464761116365432245611985838836767177848499775132743609042051683107080364323093551283763595228571565174082733259106935216673391411704174446110810883615663531454114910061697304030942098722394671750115809946967895919298673582293275198127560664763865432912868993865200340833309204473706691515211508888562848619154761222656921790820791357429578017005842292294921693620506921297308793029515376058707386806943916297406236757711498765300371489712603931804364485395761745859477128288974630699119847932456614216884704904017451805382233705285929720390964436721179524871232763708244676715468086117899524974750355935774799072500601015821403456508580250089371828550559738833971712347829949030849097942150300753198652055284585115102300295779740554577260179463222735106474888667333773843309734341221715783261658879511238211219533326882663953025158904215631920010350756353669382325855777480017893207298012768842273138081196971935874377079893665256105571935288467068417839162264935201565328841110103188225028159675700541497657599655814132827375406010761068901729078374493883363495270680422489664367346729272201902084198810386215435541561297696514709813641561662818980612468415632238875998160933041273324774429861475935071931285651484721806383190168497135770733039326314310898084659580029848375515791529913701254915259005357176188144067545637994469369372751512518212226597556802993658675862063025471766015528198624693388667540501785465261356520046856767649857103294294808054886964166811926094282023602302019165873601710504595965511644884559228145635056875686301925725159722011991824039773962840960534129598331632215133365306641404854725473314874855483050872138535323108431357011743049709999638779422486581901722726464372194729483721627774995330015773816829053591184504750233323384888308586935073623523534908006133846131535490925930857720940608401910803121078496075008172045817927729062675917248008224209063669215613494770272974196778868260223098435516756705477424977491713581591939123274921562320622179810010537814799869315990669558300500834711788682239797301904616250608170218934847538800618707138416046365340451924912741469382946236471668317177503987803699071644400551531258892182365421884974194799468331554008728192155685233673685801110130910966346386581968462590740241715441578757197794679162636838941551932400809992997749904315483808677714760714599460195145228395365556953995854324574514904965513073221054826903158985885112493414851985875879827594226430985802798780994622922164092035298281086284980186191510127679539117359413480263713614035461885991929517479118722100760879090361348131456663968860113989338498983722432601372749503346099221408767017458233384770698477570)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [126291426936989628764777006963582243330,84567364100,102284235270,110874038791,309521760167592166357209608,308311653576219430940381706,1709784646780773366659653855012440492937740,102284431885,3773395991840173693419877044750,696981374102783336584288512231770890441231,113021522448,696979375635865440794415236090395668845075,478750269027835068952154644,484784271504135513069195798,102285480472,301058098658518453699351066,309522350427382525748711963,37783490022612003590686,2198811231504886504404969624095,113022505504,27747218134252147839522,37783417958417406104101,170161387127468202615645079795671437867,20771653705709708188292620749050415,36750364151517326021168,67797605706495997883648211980384342580,664302963572076130396118206641637491348024,3070244840157428127491185906233,302266286590364541470970429,2535609513438380735319826698814,2416744297419774144189433156159,309522645683402684265075264,20771653687573164220604610439746114,24015492190628864552925920927945283,85080896402656397139494066357909393991,302266581756288517379789384,309521760167618521347166794,105505788491,309521760077484981921518157,309521760077451992008266318,170161387157184808187556202357419348563,102823268948,111948763733,301056475002715806500065879,309522645665370692764242522,2535609513290716715134036709984,25475914766627096899847914416869985,37783526058004213338723,83493163629,111950074478,3783299521305122734857978090095,2535602259293131203978389131888,3525801946881099906468214346353,20771653668229170118764887961440882,284130628156466261864092275,114095002228,116242289269,2228539926482603772240298644086,99062420088,1881880445346907620353327534713,309522645665377284733538938,2535602249698698289714208936576,2466266734841771506305476989570,2535609513438380752900200043140,297430878405763610013012613,2535592586705838537843216519814,2535592586705838537842948084360,3169281252668854067275066937993,10304078169458791172989369094705804,1393964742453139244577114759052521990460049,696981374102783336584288512231770889917075,37192671561568915329685,696981373615767788967665741560503438676630,302266581756288516842918551,37192960000856571286170,37488324078818037895839,304685908918637764114682531,555392668548685884668290331002590109766309,25962752060549764298607202233389735,36602664210315653419689,24501695552863879513411458949485227,25475914766626949163754738743677613,25151356598886822673028004585444014,24501695551654658545891650421953199,23041728504950476403144989771961009,30830530399284500837764638853993138,3109780340941191454815375233715,37783526084399740719796,25962752079892577412450068074894005,308312391481982579375968950,86177977015,3080073407070967122474071757496,70456386216624323759461067773664432831,4090301387899555467252321817281,23041728506159402222755218484400834,111946928835,86177125060,115170382533,94768239302,3179184777706134175467579642567,20771653682736427095553918586753739,25963356212772719576015554510885580,37783526090996810486477,461828554846790351815905999,30992789678531565876414272769594065,30830530399284500837729454481380050,116242420435,479948568225676996370371285,309515561052550556100367065,4288379048182891887777912722138,70452816175774495827795735522111001309,479958604479581744309408479,400169500385016218778800864,70457359891139638563532955323616924387,110873776868,86177714917,2535607091749115948459800695531,115168023276,23041411575373539355751948296426225,4612246824929923827,309522350517465511801361140,3080120554292272171703679980277,25475914766627096899847914417197823,664304292800062000911049284948660000199427,4248764971648702732978275488516,250275686990227881483047688,2416735828444972180940004954889,114097165066,3119720129029576518541408604941,2535602259293131190784249074510,51428000898531086155579285529754835121408758278910714502353778,227305210955793596409877363,27585315141253940271372237661836149,287750321236769538634388343,25151356598886822673028008880935802,25151356598887265412911171535934331,3119681441632695635102310732668,30830530399284500837764638585557885,309522350535497500080345982,28558900489821458297999871284515711,3763492480676610742045980365696,3080101211478870072072065389441,84566512515,309522350517430323134305158,22068380834827200363113491885986695,3783299521305122734856098255753,3783299521305122741453168022410,102283252619,25475914764209097614608468057953168,23041728506161468258095874416710545,84566578066,85080734083956028483959120700346536852,22717170333585490987004631731180439,3367345621852282965716307153816,25962752021863695313052498836362137,253892933046530587658666959617190630298,102821303195,3793203032468739777818262508444,696979375635865440794415236090395400508318,3783299521305122770042350048165,2080014525801965732134944946546010033034150,250273177998602546657006503,3763492480381408725488492254120,3109780340941191465814249509801,25962752021863695313034906650448810,22717170333585490824875045145940907,22717170344465971189690463112795052,3763492480381300654490599134125,3763492480381300654491941311406,111947453359,309521760167611944681116593,4169507788863406813614371509177,721426080739276736754580927378092459436399669963166655,3451282945613794571140710420006136508238452342926231385202956423697365,6277856095677404578457146721046845502854838389020352746495]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 303712995068331879276015201794642541450714946145144394824081042182392101347791802504122420565602694240474892868808515261143367656364114993117035370422724130163919001203719205482625889009648088810338490524332212554609939901061486508247633995266861631069317280061467655135845845815223218012707992094584271208346023143942198322999862860103429138163855684989775140334211207749896771951763449975698798695539929987255362166054405784377816125158782216370491177245661593756639217755884056707296707864836549930813025076645244113505800087999182764633405290891911455854405940074038871559543830029958092879291605466726875045970032136513714873536878023026352742006598254504731617804846775008991851783688557448600299789936601341271039718847296645293929024334405679357459094219754166597848830405727413065903786116468922572755754613873383333497620057590936091145913278033882564795118242593685927654891573114644260078490066983994112734856268228760780435176790471117166740236958876857195653521003610316500777887461929337122343924411072670046165048074032949498135791830207008527649871969329528468419256912738168547336939082962428579300826192994735810264435578426596059747160577164649324680931913809005597878889890145874225876320945730440191412205688133388795650855898178682992365168753852887387600837986216262018104609673760367853638625555183198301641740743573287618876528197458992407987717315633036882827309014251591597787521263248738978118494219562666250570485662718883438507836589144820198995509280986137119001569260455020548944677433522771004083324902546616099821005309070596324413178225329558163827119122608564859379342730441170489745050606489217271483325027588132166514925809330460541438759488279626511236145028603455941343606213650310922848287085604984125589979616759458527907178315615204849246408161742386319056331664059209046095082854103933591317862669932469909421832075837490805107595685476956628512799413395652308904780829249555947358546665640762877124350385292476310164496764183018167117963571300969969044031900220693713042274011676058877956052150419458872087185345052075135196983460177827151765463663999834587756804815744724415619985228627087517645014973332944441499700153230735241060911035213199258166056565925150238941697683658368320291283883712257919434088049247473277571775695359082003823138823875000827045103778877823424043327370865200505905930299929996103583655938040065908819483851162917912108472353102350226136705222401445043034771980954003841938712493704849291547021126473210677758154589422661842036803296266123083380472987494303075831908941555359068595425906845342711350601389950450288342869020786089866246754315711979020088277139857892479848992636466346629861292236651706496455937928765693966873784259659843964953353616668425282388956953248717872120273258567450377020425195753558505135894316632147694836988687115494370339320536846030391177259932714853631378218259183395470300576149549681481509022433707628881992135300071840014312135868757039417840913001206601413367679931708398005105686192084805802082183966505289372885196519024998244751375172665960754801389609426980920078672919379031930306079646258757452205575722226554189646830477537918980522619629576483004952378510668703488404341324601199009669162886584664425921294756522476388805308221597519156727370624405066926850534930146313163255737582442359451850670392463314986907763052876960294543715141215304489111175240525700655620782923608072975871374034631757324177654617399675537232665317190366483812867776920053193156604989014450)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [113021064220,86177518621,5575850607916872124940966468420632747665527939,5575850602598093892719091464805437723013584006,3763492480381408776077034001574,374776154674522877107836072,3070166259093691429063660082345,30551086949545167262890,3109852885197285618142229107889,25151356598886822673028004585444542,93547345491894019874516835701391973340565686097088,642522233876553221188050605144374569473219,766323411573349011011410109052994567213583242384807108,2476177510334501825987165656284,766323411261133099149882819487650047792631494097147112,114094019835,113020540156,86176994557,110873253118,25962752060549764298607203038303487,2505867511273465499942878844161,766323411261133093168275233440884929800218429979792686,3793203032468739777818263033210,421290750904495070120065193877817072714949323579923529455522190726,35450820450947745235879329317213830552813792521140034178419883629767202195,290413121134163928972323465766615119987607662370234317479662396725143857436124,51428123608928045808257737104425881665293658401018691294500317,18990081450387789647757684014689848762029570070526406129508869410639800063975760966741027711209966228477690787502934906471497866521646591]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 2324737637696350044740762383415058179299196079123240771189722707752196301305811253634346377409635368349610827886637831590841180982741161605169690503071423802580950789838677847777052623602958898470084597373861094804726538841972352258560310886785744189295210155271067932549760421643470742919879835238939298076445706351645006558802593004787843003828706411795926476012019711677074970721789101065964029222644286697907431605516691638977482342821784379971549418718568080735665992384046645044460667866523218456415814504510337774225401537795056318612800554318056490921144697486760518319444870460935646121764488012983242380070043432333227728722348747881058323056397295577578846828661748435481798004827922653335016534877812372874595438312874286805823859021728449566137174059991086151612259491364554608130822991983799798415283694688715169968592379882347580642092333724250451418093176914099687835516671326679369722041630112301221558243879206809152933831237834724604516801281014572168641228852542842478402712790643045943662020158357056141933794939194490833102838638380382158236835413940248224653543266714407019362872572182565835338313004018677955303713485472061695140046828189725528890376277068493024180724311391764247712648195149943249965192086793296211515232795652206809782960025054179453806309386586828637227620875316942006167381426128947211379915078210837910545875034823581162379778446083353748446634929179054432270098301365134135089608416688969259350103270789073725533584700116856478289994185611865796835545006742802065362848366630380351653670981468415876040620340572927798564177900038378287378946510648571384972593634867949014285902336845855910445800909664895441463042377244971590805869110540239455545467844095730005131602585858783488425075137611601255244975060140328244541920389754459451471831600472577526127277468310931393980801843681970601661937727258663990078261385936867743291447854194662148272466796640842451415762494180518970479006631154919793150963000879729008336775450486868856948482568976698341240312805990926293301575866074233706573003171322586801826023520976990293896574684787394730370754195107690179982324905036756252561117738971256559480964551430979472294995221759488907609425596107125380502887819712162242710343231342454971459567700289775052240401132977399468334798308480640073012128785341740907990059216262548654315875005993658602137449518891610676674000207163476212008785389607615972309597583353506117211102741005362497906974368737470098949397448664247128808310762909323002921125053223163863764188185350054509738869956277578729318733174152263474494162485272609759500482956065759376997121422931679097369339898805303723166961676849525856149607071070714783874232702884732786271648775021472643402177006890892874072912490402961015379892599966138183123291316504949343774752384660901859609497506419999355335985966697590443861)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [23041411592298500866392150830880337,109799773778,23041461111110916526566047675356755,461828554846790343225611860,2416716485041508486718147040853,29856974723799011120428926998320727,309522350535497504375314008,37339633152170875229786,3070233959825105641224507954779,696967412583903376551116235834102146799198,23041728504950476403144989772125855,162184314905398927747515689559831189269,25151356598887265412911167240443670,29856974723800044570495402229897002,3179163011875464010203929974625,766323411707153482201214644049160563260644998333241201,388074338762350189234427762,3080149569840360739476367480691,2535607095586795566837647447924,85080896313544063617944993504364599158,3070273863969513885511768938359,309522350535497500080347000,231611346997318608388455587757340555119402807718265692565197324670961430992763,34831632655246777522045,25475944477188039748974511996180350,111949289343,276877368242553078756579203,3070233959382329738058779629444,3624823851101936661010415196037,696981374102783355927101626065837685217159,374784271350003903954098057,3783299521305122770042350180235,361484464525216039005656974,70456386216624325530816945786311743375,9317956058027188911068416241286539404453251273538647955347,32470161148251430590357,99063207830,29856974723800339718409370964760471,379620269776376397172643736,37192743713720954689439,85080896283817780883480220993607145376,304674690433802035743037345,116241962914,299849023175008303359236003,302267467254038449236809637,25151445730569651220407797322389414,1065678039078857287007594720008810947028783441850046376,33649779844097590302634,35420667275173707650988,36601258895891119216558,26861378024972473800624,20284846164662158320711406885869491,23909718829193849739189,696981373615926245292694270235690526578614,37487062721259958671288,220050178208687569570338745,33059484033738884519867,23041728536384761322409794609125308,3793203041324257920268679124925,32321614270791040505791,696981373615698460698393135481845781010369,3763492480381300700669818607554,25962752079892577412450068075026371,3109852876342722328979213031365,37191554706249824999367,102822352841,3793203037191682791817545258954,270826244341085788651362251,3773395996563116707419159271372,3763492480676610709047746140109,37486702611429177890767,459410703171527897864083409,25962752021863695313052498836494292,22717170333583424789525594193958869,85080896402675740690495679971961870295,680637185043761743939122031412482794526680,2416724952245188739340851320794,26043881718313825678707287722989532,5709671416650001142840272022768066078206072797,25962752094399687247816819125557215,374785156793719442012575713,3783299521305122770040470345698,3451282950234845045738065529338686162080865959951901426322739133585379,28558900523671824005096054224492516,468280382616925646485327670351186534471654,421296174957978442649712852368830097263619631991649894386562406375,3451291176351585448823385237719211660152504212185693960749342681634792,3451291179766843771252462288551080392929612373063146233143891101390825,3451268136475298053580233181296300124976715260680169430216572998162410,3451291179766843759265956163961326968500908124205216437424910957975531,3451291179565853904090313108409913039196090774155251564072287165388780,3451268142502051407205722938841357236289021015853132693954200284862445,421299188677877386596838909069320008436539552104134385260907370478,421300393881410580839545565540889264308491443756379722355533846511,421295371390864625917745179696143467839995312921329894614981580784,3451268139488429498184654081355931332446261502974683530373655486699505,3451241811214865812642120588643734939637354730109724953353442223364082,3451269786801282547683767463986360768086323314151291463410696114313203,3451282950837741117332104703739821226890363176038216532049602903185396,28272909951363928014548271522427908660704062114153516591494630483040311285,3451241808402380914283558701789379207368635536906319292938759420418038,28272909926677743455604416330031189938612113028681717592219483572311857143,231611678281139959911144413808380789991972785623907992230786975778148539340792,231612120100727836205981662754988603944809246219606544158432671749944713844729,28272963859735917684469796819241912648367681655802144522616188439752349694,28272909900345251262677991524263198444190242080980096268458337374382757887]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 10318286931685511358849459309164658958903107448888340930678352303059694613041143971629255631304119668174256795818339751453407146206378064823994505688487838953678084282371537308640561434808367160918418081043590477086376463990469229385636673188805362587031599922448533102675164301752228243481460264220630765644244876234156142584808231240352287282085185725193302012268342035447262176270371743098984143250372074024681364283626564871228051270320465554788951512413133320920314347339409597745270677817249950495045752837500094089722990465528875583978326361046137361070374204380486644714818092357053050801482937686071731356123918739431774384399348491440091858949653590866520283941790761151727240875046392540617586738999872560404160850447267698047417423076012784057161341394957852123635109756409811348633608788344145714481790632875397601233787913382808862217814695347514042782886362850276585582856428642773479642315743092015278435146945023369590996033303951331060347617985670284378141567871328982531551989767562459625524302270848426848526380736514838948842394089751103306751735153150198573719458210756904136838738610322011468135160004520753136915709953478481129672310276991894009802848976151713629503307332440268188407103248586856444365206326414518554640068506721181673573512566438089819032069280675372916510082021407678907935053034491909687075754521182885182995099730234703854512785446667785760691588630381746028239629746600714845456322876309227620269224170551982918623622980711926313521130658015523594323206696991204647543096421087991101670798799617032034142117101472556832619055823168103499276468534440864474220847216996277541565215141236061020060897288110946578020887688886877032846367242210766196771373223550326898728680460846612154564065469544091401643426752953237567681326786891904864322672105853019609705146989544866794520741965616169040850724817076778080495345252425821177135297189606842253657923564293293065389724091399193839779211258158621310194364084735725692120295302290610993834767677106585932506690297950746214877684928826979309733701518486998217816464382313891454128144317258975193987287966934211633823829241464317155607372985256901208435331670787251455270699769607794229093988936692985727181858659777491580817424644496536035170121241364844593615609070660754896092002090897525306144153826973849507230996318501746092331099301408197358630633771196408708909317490403630749118432414733836561152814698575815361085932336421605467250307788499811034250748480762581452723327451099322591248611894271300577593666281446736597172294697279101397219507106035595355086081271684348444096846443654664544868517616318294910214891401846282707537996797621706857638298667855899985610197642051724286440789973782284166265629492014087976481684608256359805591226697988627398834328069810897168874206991480292677183756088622012962693417877425543441348476705555418275537103017591764313015140700576526288012724132071333399995057192691359174581963865019559325082454310053682080205441845881377840499422811296274802003765758684783200530594267350655826013913769252440859195375242656471358784548409478451186618747362371240279978362899556837351410896016801973930688270827532828131888734477639687606428303866869505893093204781813909769362149427365122726739706452)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [28272909944782110603455173523259170740328234593314219025518342172943751168,28272909951363928235203681241286600089088348444129150019032981966829819905,3451282950234845108597981746497091463152067803326187987214246490314756,3763492480381408751883483224070,3644650234838908650420291541000,188758245818256041771140290495912908810,32174472690159777060875,30108185147923100735501,32173968282603196323854,32174472685761461819407,27451601799733551110160,34535655966782998517777,33945288098829449795602,34535439789602838222867,27451890065298370402324,34535655962384952006677,31584104822205959608342,29517817271173190391831,31584104809011551475736,29517817271175069603865,30108185147923906336794,31584104822205691009051,26861305980577678694428,309522645737445879256586269,33945288085635041663006,360275537912893099765471263,442485446296811935570008096,442483380261475680100227105,442485446314837330271344675,355439244482743809409620004,423142632912737698656753701,308303831273901293110204454,406213243949297436000262183,324003336069786156507732008,1257819624170995367112986007593,3109856503562975099229216086058,67796956609947007405797159546214553643,680645825512462633388560897749691210176556,493257378863210619048630317,4278468278593876283036271450158,4278463445251997265129083443247,4090253029095270880087980480561,4209126711137056274081923864627,115168221238,4248709354123799555275068381240,113023031355,4169524721794883800937960511549,105503955006,105504938047,475112864947218479671547969,475123491568991181428037699,106578548804,106580187205,484794307758040261008234567,484794898125908214825687113,108725246027,109798922316,109798987853,109799905358,421296174957978442649712852368831476467472680305238722799649855567,421296174957978442649712852368830827430365363451785156487608703056,421296174957978442649712852368829691615427558958241415441536686161,421296174957978442649712852373483855582358300467083743299636205650,421296174957978442649712852368828636385427297787902265716365432915,421296174957978442649712852368830340652534875811694981753577838676,421296174957978442649712852368830502911811705025058373331588126805,421296174957978442649712852378800767565497963958698971540757583958,421296174957978442649712852368828636385427297787902265716365301847,421296174957978442649712852368828636524083836185774640017557067864,421296174957978442649712852368828636385427297788136474887758714969,3451258267264775272432857528012393723895304971767282812013374425962587,3451258265255955597537196558254538707154086832607873142153966668126300,3451291178561125229747943334052516440648252479270173479966453915359325,3451258265255759402186447686605460144467559380023214646235900024461406,3451258266461306250303362390241412677724684056424924182953181236336735,3451268141497322732863353164483960637254325662317900255336039460018272,421298987491916662904259082548513317389880377379889662012704069729,3451287887552010587335859024114151325784983236969228849415149207853154,3451258265255759402186447686692580405767294336165076022645980666959971,3451258265255759402186447686605465461379542519686706261464141146101860,30255578934535570724965,34682797512225863112806,4863988756925356137,51426725787409643830695983877221379284358263969525740994467948,51426725787409643117061240513131994014889213834497994538260591,309522645737428285192542324,32470161148247404025974,1267804147680352996499180034168,2505885652097600298778958633081,37487062721259959588989,3451189146832566700124077309016314676646989042135443313811994553784449,421295371390864625917745179703456006668857471569298140804636645509,91547015302,3451222058932410220449399579824976408004190290913050194742470283008136,302264663006639271734515851,2436534410725430145565474789516,3819512132756707470,2416735833167861145145346496655,253900692949087332160215184,2416739461273719756116578146449,220051213280179667255105682,1897341155363642507057112218806963372563736081661607657700348479366666777074243732,3763492480381300689674971224213,1897349295007214044812182776102929695683215991708020984122271670092637821360150678,256314706512447436019898520,3451269787604751581785884014772098521236176064414070319368748990896282,3070293205454462146271476521115,231610021605867615746807689540368192164210678116500778817173959325256384419997,295011698492852656843921567,34683139858365310703777,302267467019820483630143651,302267467019816075650635941,32174472685761461917862,231610021363185308204612191206059097643638225415696221155566125809820851148968,99064256681,2416735833167915194939288754346,664272391165903886098524722651838063974572,3070244848421623515705372252334,37044413121220783446191,208703562655783283247874723706804443315,231610242623510393047752720234247169114546643021062342688956088765412000307381,2476164203885642158507327035574,231610021363185308204612182226593037882572026174352755709159724210784436132026,3451189146832566694137766602508936323684695967329548029272497838790843,421300393979502268076375467232529317502622428691794351785671301309,308312391481982578569746622,32764300128355721910464,2337456890013122228009368131778,34978161647371867461827,3179141250915274771736566569157,696981373615767788967370575634328238168262,696981374102476294813105850433238800832713,3451282950235041279999833993285718037496129192513481682843285383452875,411048357058066173695498445,696981374102783355927101626065837685741774,2228558066273847025726294825167,85080733776914257301261293372849297618,2535592586705838537851002165459,2069153403604909313644324564816465576990932,28883389355890008650011861386041559,25232525848965277569521101042522329,25151356591633120091309052928170202,229723652998950395410487515,3451241811214865821621586648404802469080794342318567826119491767408860,24339961177118137820708011818653918,3109856503120181183861853427935,29856974723800044570495395517995232,3451241811214939372428082151308936140294657944950538652831307036268769,3921925832277013384419533461731,421296777952114781873739041060353122845063627247370947573381503205,27585225980556892053241344731945190,37783490024808610928872,309522350535433726526888169,3109852882245806566348700850410,3451269785193854038998628533608520557457754685849193766372455371151595,1897366487313171053888685323852468696225688196959961371072719432589318378799143151,3109858921414632362678089488625,304674986644565520563869938,25475914804108372154496887784282355,4040787420632753455921579235573,309522645611320897482627319,28272950386348419453837915676491520949042856046056566871109780885797247225,4107742508908419322,2535609509748491449034037270781,309522645611320900167080190,2535609513438380746312258525439,295012731672674566862412032,29856974723800044570495395249559809,2416724951802412882353000192258,231608254516120529820282571988501818623366858921585233143162014480227600603395,28272141499080110232917505573572858760644156725589879400483524830590572806,36455018197933184129288,307102727558389216708139273,25962752096817538851017280992876811,4129898543899848922490707777804,3451231934370406431326917208074318667270619628511790450857434103585037,35126023839124121131280,2535592586705766480249178593559,15543218850662130065307363160469319904412021056697562991214375944380171108602308630809,295010370201167567220513050,3451269787604481784744998634998735064135907080978912339365419604154654,309522645683378491520424223,3109856503562993133419739552032,193451598171349688572156193,3783299521305176813237878626594,27156489905753658497317,35420883505112438839595,290167581445112009000786220,2535609509748473419229479868717,309522645683378489909811503,3783299521305176784648696469808,3451269787604751581785884014772098519045131126348406670687149140908338,309518217906306064357267764,231612230205135219727895866110670551987089834394516539154670138945876320491831,30992789678531565876414268742539576,2535573241531253205572873132345,304684728399169200084916540,309522645467199112336873789,34481304692310739782954165007096127,62276107467147748232643990811998510291053158996045869745510726,301058541308287839143500104,28883300220580402643788181124979017,2535602256193645803445099731275,3451282953649735587186035973622610524110225280419454770349578524727629,307089590593983891093854542,231611678348552996038503139513773253730958882818647734629821958289906138519889,34093618750726335109459,2080011867264755377696292891230525643757908,220049882736481432115583317,28272963881132700508156254659849535101338904327954255496167162362874206551,28272909951365735231321881054535681799034022027206268011827198448360135002,85080896125315515197526168269056842080,25962752060549764298607203038566753,3451241811214865803662654528882667410193915117900882080587392679319906,2080011867345974132072969990744461946952036,43204940494874025228984791968219208037,309521760167550372834744679,304682366206947704148236649,3451251684643919665161395662710491264708044661394077517191089987950954,3451282952444777241305710396168718253441263398348171125136215489026412,304676020545159103629891950,23204334450932379557535878146890096,23203690676168195185877944975694194,74445774203715787254945616538280204659,3783433726238289540885537298805,4129890079943263992403891165558,5709671416650001251754816520731342320740637048,5709671416650001301324402345093825744422082939,3451282946819488679526122012239159965195863006695191574842632133581180,696982703330798934589699265315005591984509,374785156793719442013100415,2535592586410672580881959852416,3070240004454149668973682399617,3763492480381408725489834432898,421299589358007572158973183832260410028341102095614368051134110084,1383073708244919693518825412260563230988679,309522350535433719547337097,309520579431796873013664139,3451268142502051416185188998602424765732460628061975566720249828907404,1361292982525125447550667509570521130441105,299849025120596328805865874,85080895838114635599865756829499791764,33059303711606328695190,295010812923025336249751959,577178715886279451109385750502753301633433,83086161844304760256977487909752543646,231605383160464263028379000651265500016826551738810000499804172732102991583647,1842265156787323367406785075617,3763491271455481086042254514596,3109856504005751019983640271269,120973622121722617009506656237240228271,631635859755516942799583184777927449516466,170161873994446090742926733858180766134,212691246256907992607187038066931898818,291381378358321122388449733,696941491907749485809496385997084092307914,28272990737400125232853790651447944769409751195784412822564238953158711794,24339485793635942417332290862619124,443686401555536114834610678,93547479481484134845567799786482170623864596863482,103776831015484703491381318627581256230550014138879]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 8797977851806788827087245395788820572427814720805173489015045790743948980127226963948173847987487955621207959002439980668097003748533390999853595177861757170183534849845995697807699379873199314200052815221743018145581930950458754226115509324098560997072426510663669726901954388819605864312375514421888980049432635159100084893175878119568250951092293331498125499585801175532595142045358310982913381725714739940778856222810226593125705340836503424100327927999885652649714564873293258344775340888170579768123667765639893843422314733497981289658354334487604735496290098994115807789403432000943245134167799960322685091647924803660486666364460334353491356218382033817261053307254781538866065668375371070791971028660060380713856469745839363139061581837719551880171351287651065331556062822732569676285595744165428462010661999614287286872184700192319945378474544601220139419714063577815362265692912308567176033799429569344196499342110426858188522383613524095777966767996431710168068584938645600729667696951133495610187204399191570192841490619877944342755242675093191770378243966188478862155753054701899411359887725739096111199022050480017613199972932692204989961192517685807271589340956328383740538693273375293459410867474804416064290522801863811559057592853494352097448069500581544021935105071137599617573885320841803930017362747353144700353583231482682390467696272610846017128181518967118418426059814076843626365203838613419015588788722853919234357717834077510594560092196917911887106839055996198481337843987689238446565979291432388154998192149727026943565061173777009828329371642505388999273592792093962091095377793726139144158916920131021387700412686328365891617018657234165730967192484961389593792594996951745792384754791831415188319716954011053351980678929871830701318082876250371621771512107627750219775707595222567225051038813843814811604358341226772251995911111527655312431208625675742470645338917321891533061059822982533776928953837633149440618462471603510862215354662455071920318353503218957663563455511804388543505285788566774513995202796926446554977029390993282086163675274586476107154747969858833536398313730977045305482850907340890035108552331403431509395199458885929800133145381430565999035054250284815965672203505250050094675138134025774477247738608548668042913764932136736051981855091091163262997369692212351647217382738063740268971460936448167944451319519138619788025516314160998425225254678248849819227779144200495669928825945490106042405733553691844716792334399916722937642303957928375411445303382590870380948046859542512510668520127751787059702144631070865520645826646016747362904561508695007777918475775271510715582585073670102707647699980969131964781232560450987175992783238190571961505106341697148878518830955450167795299100290078891523111620548587783262318573249634788778250272667615198240022455360125800564016193406491809138260891996812177507294823828004803272417284710629531225866467642133818040785625227228826163972966706342523123838386713326861155439612266744131613851184125002345594213628696349912382522159468418422901157776845414799119499598114120205276309536047638718097935070614701498134961346436836036764163677244979796099937212510208297582148516690915689503767819867107024551926592656153611910458905631490863518438859638507715481599303224273171267803829905729857610376619031043013971724857898740419231555964713855334489086611237053922910044498651432255476466993051098873389980898316234007994257659456720020475028243785768021943995501490454497489560239195460815917825093107592709775235905296838739677661672695581393476220334557858515652949633405402359734309685850866860394617594945942188496517056190448155795436766269189531311202926593786375996657528189966454906807391207629748531365900515769233702810911011891409015314192423161263743052310401877089637827986078067312787767568628262923361790523118798684099031582724216229564659161520637039855065980315495043240120365273413219113340094610343960873421322)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [305893801954896804196719367,229723357652873638582655757,32617194543530491058958,309522350535497504375315215,28272963881132699478307276384262095595893631594832397662970435566276877074,309522350427382521722149659,51426725787409643696880622985033135404538336440727913194494783,3451189146832566664204020772914559137636774929741997324088602595859265,3763492480381156539303864474434,2387032521352044518912463149891,2416735833167915194939288623940,2535609513438380717724418382661,24015403015424706445376282373135174,231610353037983490511396489132342270807348631316050602013538473551587567377228,2535609512847994848568916417357,25962742118343085810029934066703183,23041778062448813709110373809429328,231611678348552996039091707599780151494176377478594133357146733302480630618961,2436557382677474330519436204882,2535592584787088910602568506197,231610021551931267366933173945004187852045725644802326890010832918818373671767,2476149696628070683185024572249,256317658225747985775369050,2228552017806835285576793922396,25962128096456822802563102191655774,28272977366041141562129223734746011522816807226316018506979933657137847136,25962742176372263129407868882033506,30108185147925248514915,2535607095438789189509510110052,3377179016499458388449861573477,3925285089813923651213192390553027865612000103,34979170576848733150056,1393946130908349612467946705881550094343017,272040631477986096472169325,2466271569364566459110237281135,1897367389840521646487882943303542098892167388301710518942647196547925731596737394,37487819466748268157812,212694653870081251430629978591428778869,37488107906035924114296,3451282950837373252549225320072501472213047598831105123569819842419578,309522350373304133230173051,302267762492004611255802748,5040545601560716992998840440027482803316923261,615300976753017211059428764651775691266942,285334093019179959473773439,3451291179565853913069779168170980568639530386364094436838336709434240,127329320086616624728549918290070426135774030504016446256192417059681302547127067300764546,85080490189924980418096507144166087555,16950254236503935526301952709224730419492756356,213351479155266679680882796648219745162,170161387176995477069626962895728024462,3070166259093691409269766527887,374785747035484401603124112,1897345678823412151202705148527942740244061425216172469860263697385856935228513170,295005647204103770776640403,28272491986614305977840865358971516803231675127570897057516381806118476693,74445774203715786664649797383481400215,2505882017350193135371082406809,36749301299813494135707,309521760131528181208062876,284125314881608709078588317,24014927624686742370886763183381407,680605944778108932347128211350956668230561,257528356446190115056556962,357850307612056555664677796,34805427028982903952681496392342437,37783490022612004641704,67797524626382444011397843746247809962,3367337155682124784364033809324,22717170344465970757331703403486126,28272977346295086604477710343506607968673691942477818625045653567417785264,3451289534463104617817115845947140124032292398081062617826145092934578,3070196483124643542324197759927,24015373314535170207209913720806329,1017780982646754173658777453354782547670562272138402756,127330170300722721070954904225163627793968572314819942318466794538623831516393110856702919,168832158567090741463261084923529796553,87498573974402782520259090128036049697058362477343015843133503422672827799635569299910010791374134230,705671212898724990252425888128092596421156537771311398472367994761393792865760769775891202517980131069638147176333615722036612181986797382193653201796013055]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 78882357052333975956506476138994801170142532409507435293715839298352990889025269537100486808952420907253226187607948911751603493994945672868917443373502068751240889600487046256654342817984580307583845782745116951673846245927264112562882966014739110535296918198099209783761783991455329169196965852481791633102980641876314372638453335074683617558987159970758677741575154947323038310383928120339726230326308123998692545456817819988595886218642671817954766371756051569417580109469333532082144955659336804908290690250124035428704368397662943713393336784407566771840190953277881699063788240861629516791143897303914083169085436528908353534560392123791182572444716481528283573961864483791050587408915514051686606167882029199820942398830870466801163151619854083460054695605435063427845761157676445052938194577225972760632304663653019742420140641252766126815090306750209050465530419991671179144679788729972165230439004089490498989238384544938657187041028880905450960241794900263816100133346123501920976804771234013509604171040928388968779687343289121579031821190740443038812677548482005689206664247993488826594271704400804834927230537533677599969055260395044289513104414033396787531359600720661717381477556022464557951124823476898896051399852049187238019321794778634163414721857273494967002892735926499768351360552013756244408015317622722010490914978134737306310101997316705315605854223592224135597949046509271822267823043141122212047744085431030003740379238527422511956462968510062178407610025236383711056012492453423753833408777478982587525237006337097217393198152417944493951047740431965346395799048545154079719191942731862915971753571942010775045885822987761593364194595128380446427292334990203673534546673103374685918540909806470647061266902129339621511616437516716784080041865392175098779752901275506460169340517739800506076623681387041292829370409238748071295567166157180116940403208452581636816240607980260847368841574461355580210508758809605739416863393631495173562594507365695455067864444477822323577714183878729999304853316497115188799622482862064667270311241662595072102244384316544145430014380564995767140530051470896732519054692119874762987680387208963071263652463890416218982425193157504966349864647849558806172325059539017417621643976914252461002002524811617591314873403659308229060653305349629983615465705499700884254467988933356514524580988335340617633199959592502722374898896737613892771504727907292256449112190791833422022949743826348454934826606425696424130809486361412545863760857063745504646673981432371496449677884699063983801478698154906011328853186070596420916124263301948503577840502863340319074721760486240353314890228131899635760583345371120325514212627516093221028902426051640676379962082243789327920019235580108889784005327027733715178508005468460917426512573373135511012056381934937413643575853819414165208066088827104492708600371590949812076139659170457389936718055556122569286026820371848645607098282988409463125122208820682045754525805780709498948091447051171098741179198241906196365769766339784468971608286744809617156159239834837526794512261198322336497)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [25962128094038823589387852846210100,34978125583382422363263,4129908220029492986305797823628,3179170269858320935183270419597,478752777568851908727479457,34388009943404070902946,281709381649664939238497444,206050948077412309664923419522236619976,421300192131413668030384279931224684703268838277001205676459859348,3169263123504034417097611058582,2535602259293131190783443770775,256314707251099346485910936,256319134469677043489349017,33060384707474399075739,3644650234838800546445638770078,10304058361208794047365393947499938,3763492480380742148762907876771,308312391481989175639514535,411053226980487224038825386,33797822254624552361388,276871759909884328860097965,22717170368644487329768272528842159,2931567749578026543114636860849,299849023337181875510746546,25962752021863400093087526690987443,22717170333583424771511195684871605,2386996253282290156061313080760,10323243193606833109676427832760061685030465207014581935546,32616690140372225662396,5709682301696517132684382637595283649372757442,37192960029470452227524,35422018535405181607366,30698553024673011178953,299846662153929443692813770,304682365846738904432778700,307104351286022945397317070,26861720371111921393103,3927605124642086352,3451269787604481784744998634998735064460970335508622309043872335830481,35421856282648058961362,421287737650459797876467368619128733964324898762433067565932518869,37783526058003408854486,3451236871888610847001920195161675177486754866225882671628522168950232,37783489989615380241881,3451189146832566664204020371473922974731883305021998447823554031295962,28272869506508619188043886951204710053924420612069157097097643461377433051,442483380261466868974722524,276876482798848542256012765,379621155166037737070304734,421299991828116496522168721344095881266210770993909678654511554019,421299187844175863469170509676372409369914220248094730833695251940,272040041236183747312164325,309522645611327484350406118,309522645521233511772429799,308311652477198167364378090,301055737187024657055358443,499298908349725261288807916,3109852876490368361153159929325,3525804362961725590651708677614,3451282953449309612543738581744219952021616883722817009711243307425264,4209143639198070324804252409329,3525793483957514632296224038386,28272990816392379728981620098525576156497397158679114792967974622814182902,231611678213728577121920751839826706068157132863810400503340074519365455617527,2990941722028486155076035452408,1267792054142494204109090364923,4090256657200985375872209493502,19797890003100454939208970683391487]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 2118579525522003885081252997781802165895613582012979508297173373562963956070605490227277091628984682591968561476184160787646414239762554139034005631604661079402943837959148352627253362601592975071690940040554813892885127697381943086093672483585363398912769586145091541389086453910501431266969312816564878025320867181367553292392369364751048300142918101522473643413670557473714010635834033726150825386242180768032945528812589317832683132944757770764760392305474785333799221593153831966791190211979633447778453221333638983197196021610794058664052396021176810049064559430557270822089294679225760774821430946056235209585483491686413281630188995773613849063251297407578353720500390911912704294007804643317191538216390631435287242136516060134291857713336156089594479332568689383584130626554871399071229723952070277667503353828001860884222230030744800200827983097209855830181001280494739864050983100185343552325994013826977241973900498515290052028096302543038272468364367515495887419477490425668717972271441478763892948893790022417076215818742355721734906483428716499713441018251585377548002778529627401882782824043743016420332159600889690346185699385873935322725337146272963787238361380327259429130728046816464506589716639773990126280283356068444836212139654725079211797036755990594322118755693745910428366573657053701633577231396072582821582685660061875478606542625633951248340894754999941226805900930763958976185875228626491144103309081274839101047013708701407881969773307631934182820398489422752928146691247687810611150866064294079462327705766186877929060407516977569552287687586753107183203054370677881469393587954438639061942439547373676593084993858792609594199375689554108586965619913068556303819060483875519301504929040115331216870006185456185573158627142794614412666177837715560964781468996666247603676873890903177981886052392014979765932791355812479872668009831047601801259072186198449223963950936668562845903656757752777887988153701331967251552658495615274759795453488122561416870592040278074830819434234775646270665838218358167147171332866945934827112761552562487737206736659052007011713067790229532057613147894364158294340280157952581008776857498926059930096962818147270991104390633138410579314280407959647413736630228756963740382400316939600508770251613802793366805431023738595919393097883196279279181539027724150434919752267430030753354831744038181010579090975853396273343721605019184188748972418414151476385202571503644647329656396950761442799468235136670125244320708163768066516844449448366614074141613500222465737446027444017489610741493665252758815693601796801432174830853792554947585389608617213963456467492177780444751362859799605436445435418462880553694492017812647295631037636167250646716081745588716082134742126541869186238654805632476887908463083972082193385983187209179909555688527587613779265513055271432769257505838579820048150476254695838261112358774263849381614736026250026650316570883086187164289539386426266772334419189615907115553820670308740246914198250838137897211465476619025580753008635568620079279274656725865327340681117715480648864551459638028)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [10304553583165017636569135665094144,8600633083084024112648552952438273,23041778053986333224013949181926914,1897355631142250897696340053330875377176781396521225184270767610442852721828470275,9087618921352024811390322480586244,78432889877505310913108224986928258565,252582202588480234453816423091140697606,85080734083947566003203784101304638983,253907698650631607918955630976775790088,57163132643667681455728475384666267145,70456386216586847059251190246918004234,696981371668389068341547059906725385379346,680645826161777091258467295845198891097619,696981374102783355927101626057038639701524,128617809089700860333219428829049656055407378112025,1137445807864647083870656279453923267145172274601893402,305892915610443749014707739,37339633152170874707486,29856974723800044516414816594992673,2228535090779325331316591238691,2228535088418015971499210841637,2416735833167915199338140573227,309522350283243140362935852,2535607095586705494857716997677,305886274782577214113619502,28272141499080110232956420977803878642313114671236862257567486556683279920,1043076817888637500399440361833604653039370988097979368083706180841995807261681356290046991923,2060180080992452322434877005433,691534862065506381993547226121776928300685,231609027349948399351408322413187756349856920212047864836995639315950417485497,281713808976379604833345211,15416364608281867225941056737025724,1043057917480630067180863285674397815634213042898329364347269991339131129935333623593582894783,231610021551904935678160232782253314368705389549223553129591322813938965323457,127326405942458820371966808769273767955465391330090396370696289012954372274924754811395787,2228560484568226127152182828748,1897341153817651325376025930427569485375920416160715607821371323388958371237240551,309521759915375181981064936,49819738703291519014341595030566284085296597038208061645004523,1743228743095197694121862143725,127328409423509068749326526997103050324328183516876243167935543900373208806700534578716407,1842262738935684133750389153529,38482925690789666040974620690223943621998352083380890964900892698909047408266294187262226476176969677165556571904,307103760846097398615809795,37488324114002409987848,1897367391497102540912938641770319378196108036233673229042068520559776636571918091,3109858921414614328486222700300,11330150744196020554856430613470146367928868624,309521759915375181981064977,10304078168249422613473980783992596,308313128414886849001103125,231607812750434443496861517639696844650634326771552417301404022698956972531479,573444107218934564500492873787456846177702102804508248220127075078633338745757314018075503161176071511844,8544966772588003730053258002483134059079418398580578999815214142724482857391596810759479332085545,149553565999368174913347941166700076848,149555107502112133697378280161702846270,2080014525801965732132583763304575209905987,82219369763317445609812387722598224954527704194893,3109858921414632362678088965966,139587412267650652500119470722310728699917186735955,4697622767450163951232011876621003432538305681584591438686919083744766226423178883868341848495366294974930814,1419773425866699381726728709482563910663618657922117712756416723176498323447489525781069258754494486303032112302706717117359940607977,4697654126337211505871848095761640076398581617479054285578131994450771916582966970227812918556741299977756669,11374719560842962776002183251318406811455266815]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 22850453502538784679806607630669603789087743304731560959001899060283855410278834985998064375010836934492691198246974113539998548279599402524127727347973745044614925811219415995771225874249392567377052098926127616416949120157791443740455520010436490305441835535506822431679722735285790206004013731580898408018649019195252701350425567576740756159104470903664870495955943604751479153683580126822047623638142958519546632624587731513581423715157511941930569770195575937852959457767180540717845732613466946070364704034163180103124135183555530624319786350719292681108400637721893735370431290285090572417879021269023555915428372509768762865337947514168389577648333992478215964432241764482448812734909736464667625736513452365268862851378700607206758000215550052841311043742572212774298693246272658062096087483935228673889890752139346616500006841164481119860663270857673872360265564226876633864950075011851543038175621270939985577821629848958209570351113970301701031569184075535250622568386098337632979238003441774725689423118251324018934873249113506881277595577722766621321451465054099040914170091125646023464656405221685540888129837229241053702162896757842636696056842416064767213524956495585089985801785318721533742775165491039182007783886826734716960632115675272276091187648678798297137557564812933096561202037404776068958890020812737964946980090926571315225832029868098561794281480367910367097290651011897348990344081848860989166612520703555257861967434201465788065777703253877061923109953080260528166656609477430095395003499798005195820442546636909913361522532875739398455887877340545060754016105831432953230867942702628165665706255891312137661755339255179341461130435940290600411401701908334919018139005414882851401075214023311690082870105946024217186055597018383611413083084743048677520037917169693274744875420392602003681813418745195249938168338690522474377897737850828651406682349111374697544712027740224102573776793030711218177784991197323260614441366440313425691855608818355013808819853292263576707112891019206758304919407826726564295252309910661147174654344403488636915595647678640661592757074203857862459015797727317969770880246033707569272492322497147731518288900803596304611315703456428728544589158562001463026058408348386204041868656603087865486305280678570862659911308054003236818849879422119811596200201816606657808942999517984608247174759712267724080935607044769314771980552500117299709940392415191475506906118687248453230830287180205832595171767421075988680676272782014889514018641266715406659065829020345258711407087376967101652197517002703073643093412413175204478212677038942854089491694853598793005348962653277372012642000356278281238969328974982763618468147224470400994049371926052577630551116651712095880791897999682576357802510251614696476584450007080295352377543087131230232403579358660058888631934439277524333693858499431252802753379106749138945747276513372033463066890529443031224631448321561911599414629275040556650023208797186642361439945381030133241075871092089195601353205728570337595967574470805203095071907458)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [127330170234007476113206040657927159577450917492129534214166466337591617077838163873800295,1897341152050777295714460778237864574298116312951107208630886563886856470507987148,461847149182795861154799883,10127448973544516835491617214476264890943396457424006062362,32321794436768246931739,2535592585820304712929216274716,28272909931616466863562265041784771067441402289747192302429324940791423264,231609027349948399351408325412189249979118971032688052446774006415726197088617,1897341152050777287486737026296587008946531387242872749850896029674675570926854533,38482925726629956016730741143869312200463554428399112869934476112741253574992204395124745531935000474963839721983]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1779195738456855634635276451158122305932221521822783087212589252123638663790451598624298888341521032649947671223165409538270158192674470928720559863043770497205500965346923927274758955702655172822413687488803599125212139904300746098940805822323221344626045527742012234536080868435813710265634069702878193702146571240791714158704845915733080016514893980000790862566095467660867517107267072935981832235304752791983512651945983003944702363884518807364857486442440240513564029117400696778956993469405776807805272928157399870895549890680327085854785003896882781985420362881579609834725750274735357785468691676318324120304832656337768159176377837175622509310958425483632885110320886116606274284972256436794065909219658030484259537170383387154321203784430774330912057749410508227835874232317842962734810487254461506866430208197491401621622444107681831251866304898341902282936256888168744716104951223221728373296225551024948763589006691821046199313615633509528592351944799164855035604789641847861033462019200854645908916959692471299528474657018190430533698812628009450303983418981538041040310889233061377715637976348171958977742349368002882266427225707176511921525635794095655046990574027798995064995067884098416347053744532976964215258151669329398120727281510143258138068707335758115814401784923585823533849691561714434822827123431398598962408005053918169109900894181395505192616810143212817881840375142352405649704440191288703272235487620125949521238923555787467850192573973787551120689133728011312601468257085470647954101281116214561029345687068426123251538110571919864454240483100843605884354270652604978839492253444418000623709057414459147094750384643460161042352036121304461392979487804590325369993243783691143584140262005897923629910249645158360369822277822276937750759971146140997710033040165920460108980586146978418812398661757034883556074212892979412611449861443441400401262492902345379956502256940169150397658063185562349683795989188231848175884092344857257519826070586509891957308534886687649658754585264521098411936674557922459148652636619233799407176686199291605431729620403322748725797517024352982697791355255591438531717936242060228239783556453770479279935980835621784562727432005205823055475122007259164407453232822403506960306932617047420934471577998498100863285912555677690137287961441913724162596885518725013958666046710492234992809319940054796982699284082373405809120907381209865425054985666656753317017897965552579061994352783884372653671651324341235699625639129277155529713248863238883457178525016198216986632469983537244054042602542447673633580976733355088958289819431035524914326651810747573015524633291987889591870986612253984407984564998268680801977516405540670353740588909105268858679362760516536099676462066923701920384392940223642855898595144130710484844420066068013647189593504394119798464247550238655812)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [28272586346429247967701211232078583534146566809663807119926995348221600327,696982698705854903083654755735878830334611,3070244840157428127491186434728,35420847241015636304553,2535592584787124932802786140842,83086161893841705527436692252888703659,158853131347909094924589254152587584172,13871934742031161713619331778801004199894819517,1897362868478950276821939381363002889496273459996589061574133774170068789215797955,28272909920091305901489611374942496284630302410477791723453349780257514308,3109858921414632362679431144268,307092543171918399801238349,28272586346427641005125050966535805081614748626506726188536365201056605016,15543226261354405461084945765409612071649371794217979999409513310752977823447269679980,15543055800924484675526500638122132469517024146089627315723902876084544278484940137326,231609027349935235113935368681087547067625786978051651159738918451323645731726,8544917872284680189177845535451037049400006612575223941211392818033713868258812696595876681786259,127329198788398244145467299916611518244252739461252666312347224904015298546250058144949188,3343332903913040234213550170691019758352015641709821511014403072631750,231612119777201894181944700400296567984637084494795277678134569471747057001445,3424321360070951394665165089409927915428050320120583247978773198709736,11630828275538989261984123214683101727082547072815367979587553524079897769565004571315215007658779088261985271433536680244095540896998399]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 375875710608827980626863270433199142948701274637221618732096733534819928057650355163973052028235790518753209023334155383765729632239751591315429952962977731334178319717408238209138171102209376627539251731981912342770944806176966726997003148294884766983250998013504045622003927458735544799337579643995696687334702594161189545965967568856517784403377134560159701163919820194798104642059683274206315320550594199586682098839459542207232736981990069378239863712285594046621228172523485945960500945728390714146615405570895068417119123540237326868760137276931670779801184477376175822764436119100495479469341788867500995240548756550649938969906590924722780982025235588214256915938419523304553569438719718246827762493250166207678195256597273407724811410008247684761085216977470004046592831687718603156363062810607458177876982463138464598156738250068200983776764539157421967721127586909303283019994104322507512179614078887183055182663601092773897000686381186321440617009640562329942060371449655130481218976231277615173224978269250138101730603229669140502283149050522251752309425892257272285041843076634622563773429691793462894142620805298886340027191020234142907543282604591343806730234203460589459968015051506343651239791966459502529457110284099023637114185738199745787991668019422161131454495814564433047992644266459600945419689866296193204727465182499548258682321759728750573759250092333568445826506172642515389599154126248163908440892759798842955218141085978787946491009411074519462912023844425256926362097801858398133334870668969115304571597761765889826542563602331470264326930896480506276352034868475711462199921829946315029837763985842523490905375891365180624247064350440864535402977443284130910098939810479709160953943361646159600266336772249261351608084729331209471325671026088409715638985800907451888428209604730051723030233992636911084056460827701130455613444632356875746322721293696555995281303638114479596905054616962091951127590530715207328377591760602598388103297357271734508510469493065867081157918293765565566263135977865211838318085741482052214545125359596055253802898415552143059257980642837293046569538388412133338336227009681955071037759797190456560759304156390830574433954248621514874175740910222909509744194193662701009509553813191145058462458837088192135576010492294609079366690718458837756333746707511982943569925270935372074744721300246839903921799246476843974596807234970896387768822955083602577790617770035522261365258661425622381692212953713610366089832478314941037111419715645323243017662437974315077695121972076124768018080126401961572876706405886205375720231484173270484147843481830635097332961549125189308479979602944240810224873427279498650389865798357839355353730847127223425343543068591329252596176614857969199522551493193029876786258224532503001553051405175435593614149884749191575580680014429260499515020093131728596958340835652716829824810858789813190629154001324151369828764472559715329108849007980621484018108528)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [10385851542738602978499239236576367,28272963879486592319207500599340701751082121826408792421140059972323681392,309521759915322405422933105,430393531643407235837731955,19797890041790804217986280237180024,2476177510334213595615309440121,34536502762275232359546,231610242623510393047752720234247169130886178159248421056626137053908136010876,3070233967941727076852239115389,374785747035486605189784703,461828554846755158048351361,2535607095586795531661597353090,3783299521305050719057461847172,960849276335010646989219394831348487276977704111645834,37783489987422799668365,3783298310312817347042902779023,10142324031407546594694035724641426,3451268139488723752294277098285182017481207049352676449561863978394771,1897354724970117651117073478216847297368496610878405629436578746140697201652704406,23041778062448813961316353404707991,309522645611292308568745112,2535607095586705448671249867929,1238011374025863440584814306461,309522350535486500937540767,3763492480381246611295070233760,379621450331966117467989153,309522645737445878182716579,305885389230764286928856229,231611678213731868733637160849032369334758032192756341920897464347639466075302,295005647258153567937766567,28272802100057120621712299980090909922444369876364054886042122387536651433,25962752096817538851017276697388202,309522645737434879845344427,3451289533659169639217504494628925755182048919191817044571691678606509,25680461966938727556271,3179155757435102593695609922737,3179184777706134175465432163506,1897362867263798026359918959189158996897851909764304183617189506566714942544585907,307100807313368986607199412,22433835009961551176886,37486918606071882818744,35420883269812655269050,20203696714369596246749858442814653,291385954105731089848116416,2832519253416520878227651765442,309522645665377289028510915,2971186667866800910915966477510,2535609513438380717723344643271,2535609513881156653874959262923,2535592584787088904016773522636,28272909951363928235272526737414709601953251221859083246956894325199250638,85080734143406172115689785660422923473,252572792570564107244555602068406969554,461842574390338157274932435,25962752060549764262578407898850516,85080896155026076140375294866635924694,3496097430124663032834954896599,3793203037191682791815397778648,696982703574168036743981425095202143479004,309522350085040771729630430,3451289536471556451878794056827340664560086175469442455415856827376864,276871759909884336914474209,170161873994436420517592073447528211684,2337458098938941842632099407157,30830500685095895032000235791361334,309521760167611957567563159,309522350535468914121024946,3763492480380958365525756192179,309522350535468915193947581,309522645665370679878854078,421299188530733865777088718220911877533252734509289857571949028800,34156746455654461759541632499164609,2535602259293131190792571594178,2535609513881156653861535983043,766317930629993126208517023389662562436894024381343201,696982703574227486886433140666165929944546,212796772756637965832398307,85075865770817532749033080858889463269,2525699946428766116524559082983,461828554846766162560099817,25962752060549764298607201159259626,23285474029140240649479316111664622,24015403058946036005546128728761839,1897366484441613166752482411722008451272033755987154483270788419822696603287725554,307093872184388361979373044,29856974723800339592247008747103734,29856974723799454220641849069544952,28272977319957973778089098042480213821079320543382147282298389865203410427,231612119979422891570852898196409408605793927458528691854021093323024959972860,3644650234838854613822638237182,1897311298298370013863238868850323546410228780534107733516943195313335968662169087]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 15528076802308562194969946489228317950115558516292135902086271574305101947506231288462116236861896805974468462136117308527751120509828534574204588134831533785923200425582179125593680625345756198214347698968436115540135198951509020995522298848746429496808603277107805167873522265201461902158018146425464789136477025397148133644597098592762402173629516054061991913053072818439725558160652293580681457450571516467659188684367677126615418150613893627178687468968536139441236404917449632380577128509036126691051072210194795610777273938464759810069917499655105368222099279458188256848427579704374191439911902664187177803151883142193463372810961313927147375851634554482134373890572016116233319683148720594261012128249562966599418159317094112584593224348512687832021718649722817004234164668141859678463505678343645257754880925293695132242624953367905541216246589173879804789170353303626230412685392525995950924914963772636506562036591059422912349363042898500766526454042917406576413809397840644007717576383357814723946957819341219972153202542405108106304917536610933085751738188885663404503273942138003717316949523300859217364042716248706798927449979650314279798022255687088345281655175871466838298536944496585941349740402575746703858259870464009562478113592148545692092583267788691663970617945063879840762866818148999719473948825738630754790448302758029691474621245988069539002161161784129455681992196638193207975474222165937297439199784718055669911397912715964043688292049167761408456754353004741215153683497307893326204198888884168438936795116565927823082276989195104130134594101091796656349456094691822745132363624947095891748214694787688476455008276080666326080080549571741370710721652580213413826520780346379392710866835784828566287654786178098393608684623359145990739541683859949344305953772659354605789109666142845414034075970050133967335459684859031646627544238987257426932708423656709164722505941849283234746122503389795708722490058458941093987188524336755476417074250416436244275373957949041718579093412995986200033450726329323735708474123682701301100915214157566933890427918642117770056824524902375497825396963478954898298394913484654551402292588669977675386921617854947761935635281959382963975009308992258228706970887216984131929641654993740741379263153476929730325523050459519458135381987702848731599191764315858411673148778727051429609844657651608779462299512928745920486016839072841292997159007300586427429746262932206617975390913578920139322083790754503050874376300583360463916952422570989223332225058625153647861562207670406778542598983730874645994841719745327238484909831234721263710223598158300866464971466912381125792267250922548008670763190356718596934422041335942376065120682737721166637881780850656590513338863178704841498208205318958796919975726953387901460366382879379886509380198153797515468882336897942543338690332110054083455227085250690791971794135298273597559469339186747153022659772787486928976532734704473165938568386097442886396618547485473960335070546543120726576614801945909842767843595871022338968818676462772762724273336879744987227010573944855098984709424026371030838190542294343200502040261849101063944552908755806728702683348587978015250998437906475885013218296135111504250857199393311400)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [9024387428850178427128082408408835087739501991895963280910,3109815400085126236027799545359,3109815400085126236027799643664,10304058361208794047365393947600407,3119687488328099291270843737624,24015403058946036005546125238117917,3525789855851890215112350803488,24015403058946036131662312263231009,1897311298298370013863238868925161930983609799044766368110981575705395541903091236,34683914569881133917733,3783299521305122741461758977582,103778569950866679246140829749243697051873348953648,12283131509169628872703190412456537693402229525067133877443137267226351618266097846395130128279089,295010370147117773816505910,284459821729836256161151891792464782906,2535592586705838537842411218492,28272977366040538764188231605792640971281354082413482439537380721083459137,25962128094038823589385652212344386,3109849250008075445639591142979,2080014525801965701904715870424972638725702,1109328481019049873395005072970,28042221911050895468108,28272963864675645943629795808053339660985991395306682918807633726744208973,231612230420847707173592519236325461008926177402346381531422004807969167812176,28272963854800007251820852734363103676039878410577554655481270893636658770,696982703330798934589404045295049543493203,1897311298298370013863238770833472136258173942257652100193867530413742896296634030,231605383093062745832914889014834558211358072584332197873243886618455165773487,5298050807832751179447751073379148514444277060947307987300849773848240,5405890594501353738626419133727227037138825638637470277225264214845105,5500250407836380977907753686755041582015824648157545901343490368775858,5338490727833477139139751596232923797974001781622302466456868707280563,5405890594501353738626419133950472874658094642678653897659627732903604,5298050807832751179447751073602394351963546064988491607735213291906741,5513730381169956297805087194075305559833374216327632567149678655841974,43732916042411844723832845076473976121866314653055010119639780134702982840,45058051340995632971020320029398893413576337503987230159791419266131994297,1897311298298370013863238868925159373266481595486031409095552818691255007487076026,231605383093062745832914841124348906152331248885987599426819768295804637423291,231605383093062745832914918958446995908371052427173658027007895382176750806716,1897311298298370013863238868961081622456523552315228072731134090840578475333723837,651671231424985002336395474867384065407432606732239038687757641406,15542774155660247153575883149629039554510675041462164511816182264913324525025361077952,209388625302675836594569494125036558933263458612023694846911645045930054894951381384865473,10714353034957809550368966676918526080718995319119341950359328011967003874837626784544966295365314,20771693301649698535789818816440003,231605383093062745832914841124348593909229368309591557942431722020556805285573,6752763286260635908131835325603948907408046163170653015947656469821091366875234060994882409677748469909857990,2466267943766762339862671664839,302266581756288501005002448,56377825827973983315665,290168910709783553533028051,231610021201409172954801952318195542375060901312696513528441957252092832261844,25962752060549764244564007510255318,347239639440480537404112058000539780662836614920808161,1897311298298370013863238770833472135945930840375939958538012808393102905506473813,3109849250008075445639590815587,28558900526089675608296524681815910,1897367391275707394704003971912719161993766194985922746906079429601243909214611304,25962752079892577376419072032876393,5709682301696517112872505862614483629014394731,1709784646780773366659653855012436197451671,15542774155660247153579174158841788619608581149967460776841067635203859346933160290201,696973396706349789276969820066295390447516,85080896283817785163665322033730824093,664292329748109851069134687919590429304734,642511599809138600658772494793726065518495,411052931922660649335400352,664292329748109851069134687923989281122209,2416724952245188803124070229922,162184315222353895374032518914072782755,25962128096456822802567497016453029,1897367391607584417169484979717032950156497030739990066789544583626055530520160166,25962752021863400147132920974190504,1393966071762472661178631184192247465715625,127326405883168744682026211856623047903316574449601343189192044266214961871351759138662314,3070215825937757376390993782705,513810151120622790387410866,274490611761449387114373338842778412984,31879288760580645824442,1385311790313333707407225094346688818405842080078042962398076941190605678170966344249309865917,309522350427382523064330175,274490611761449387114373297056504293314,5709518932262241315602464264299583217519503300,51428221664691937500360775523936376229471438109315882044794821,308310915688428876219197382,3763492480381300654490329720775,696981374102753636903678039636835883296714,10142324021732450346710682190522316,290176585582277488735954893,29856974723800044570495393638950862,309521760167576760308508623,374784271350003903954626512,696981374102753636903678039636835883821009,85080733578840224238141605506566137812,824296063553327684749811929144695873130266801547197343365495426463265544627239756428199064668754327840728,3763492480381408787072150284249,22717170333583424789534391629162458,3763492480381246578311063054300,653316735982306208378550427679832492162066698420167565913215870942,696967412583883564673603673563082477545439,475120244689819433395431392,3070244839714706269717056497634,15542774155660247153567652010471605395226253106618474034183783233736021027944761862115,499305255254808662464243684,3451291170123817711107920102710881633416475016006596298987785241405414,2307781390870665064049204209639,5709682299700078673626401450973231254883772400,10385851615274890025139938101012465,526859289203391141149380447996189729151819044812236788,30992789678531565876379096182630389,2822658041669001642295201638390,4107749086650345464,309521760167611957566515193,57422600641804493334644804256793578404299206858073884204215743255576842209862836289289152562363144461039142381567]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 939077322904445969065051157983215613980731760899566903881187969151178473522270952584778735053356905064590123164524932063388659881075276839464557405751211195667107564190676158675276936158624492776900727435517330337202638443319738432196675221639785740272622412939090975286351932124540432983582923558751529429928586819332069147174717776064838086271125742849610139703632265974231601700128942491984321604981144400407365636298011723758066031859218338926192632466590484881761627891618477776951766870998370184737097255714517421090973316042729752561216906922650472348645874572533800245916725628159608424690001633086866051842175912203018172905886196388081090070341694635782567984399367440302355230628348592747468649484540803764685315377443136657157565438308364202576615509121341110473814180297336674163896721585740163539617175543448160873549823934468908153152835997309373526916149773174903219554194018165905793957590256156612785156469460661212232428758865167066629719716285694464954199579509798626671989422324259397607454051612289152422287123385160832932558174017739703847016744719146905830613793047437618996158759849286491622106869584380171593133774924140998296439962118621593526578964166592210804352276317214114446106145809927175067893267709031692252437449992518079393569263459311342134581376374341754204821791164678762707049298548899371515617202678364024675000116040847601618374723211124453028752762185673039027654387526279237629921086020506753716221495744501011738524528049240730959910334309888342568740893415010908527813055175196447471490415885516432890036120028492775985930100821679536870444234761114229285219505852493246134198090434527276794676256159650554338326586595352467195356826115198629944380138852380093426422588247500455462331982531037391300619927231101222281568847708315824647589733289481202567558112140107182322077082451813733182781333448688979871662710288927156009871963276565088162663069867840791557117123949133208317787293755186494874843244931212250338302916559719371873905773329897436576533459717318122531506480862663873710040799525593849634600583314224848385726794779713874472281250331971171155161514883837989755275569477008546209877720274059396320315305543583122114650021329564168427628122059872776730745538178877982803710888583779653663639682979828801123518934585910411223802568356180798549178980394323133706600408639190151287431169996727664768282246520113711989003045338563956927792403158602689753513749386403404557638590064349971377802408262696948216806222828260081385437482922898942631100988179044525069083774780777757565808362394449349617614729407913126601189640315080940561003022433467652764974054553542540707029495246845687348409490143752843456021627941482703726165926122040434375412141127260153149340730121599193433980623491546331000564543232220607390245178916562941609135894772982315487747558690521444596211723688178763957205094898374751792467228758851348818152215481330665204173098172553552772340675501937061773430034044880558547340937837783446237682945811759230437073498214959383905483770082879322308683258270594857466791983348018323323722028843632132874907961041850441973310074047225360233204527662175610206003797070735585483192200092324002936826657627454727233160320282166120456030302298245354009485394510893701219809906633179822401232397984428950968682501251356029067446663226132175480025352569984964293288249155710)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1393958760278249887178221021078019966642177,22716853391916786698027702912460802,696981373615767788967370575634326090688516,696982703330798950301454735186554700965893,291385805829104797376522249,28272909954654937472508595780289249257382752110774483772474673126888613899,2535592584787088897419703756815,231612230326469790677405686914122765054499258987673027339947910773659147347984,51428221571904121549496411053020833569980061757400036756334615,51428221679657714266629221406342108916486176230592631284869144,51428221643739850027584951288568350467650804739528433108690969,51428221661698782147107086347455229692068490485060532196780058,36749967916137334843420,309522350517430324744300573,37339525052583531096094,499298908349729660140627999,3451282953047354520907290861500819043207045271267139583732427833387040,459410260233429169751369761,1257880076069948437562737535010,231610794817169297025887680958394814570897384842781882905543629090417812613155,2535607094258377719380438394916,1257898205234768078945442572325,3109856503267827205044978919462,15416433952269241792575318232868903,10385831759876785952599403114965032,85080733846238899648816541357413541929,10142413171556249846133802480871466,34724099332255402363421858569463851,33507134947786305012361049418704940,231605383093062745832914889017757829094962260788078608219972266649548694530093,10385831735697826784416854743263278,84416120086063570990229074940846417967,253908023169185266345754480522927450160,83086648671663730686843616574586759217,83086648671663730686843616574586234930,7009594804907775065264258332128122363806055524667222192897429596628032496321147007969867256147844782841702452,3451282951440391968683864064316867444537201207706971430735907046467638,37635591797640520968247,28272963828466108448658291827741956499271121233229372368332820775521134649,4090226434055945436083524839483,9168609895973645505203130618914877,231605383093062745832914889014834245968256192007936150344964612033009842169919,10142353727457689917378763070285889,7850815194895731525790035860021832720237733955,297428516934256595875506244,309518217924320462864623689,6972997375820589744463749725241397379818452685751212332172597326937773408153932574412102193996527998744078414,3763488853160777663870545045583,298637885547795384210630738,15543196623104787554074861903180727914167937630094597453569636950301157351165250152531,36602447800010035341397,696981374102704119302106624425839918327894,309522645611318701143828568,2476177510334555939558418131036,29856974723800044444341829394278493,309522645665335493895432286,25231872200905842596323598260545631,1897367391607557453932813124272274029316350573502985949521067502357006810547660896,15542774155660247153567654220698085014279652745984140201918236865756863563053786146913,2466248598592465264361053759586,309522350535431527503636579,309522350427358332196890725,696982702600107256336792506625923709053031,25962128096456822802554303682226286,925095516275833449773617130462134671593877788280065386972799737116425750251213932824220744249959952623755,12283131509169628872703190412456537693402155986237644381668733804814177785886939456357128073029773,84415146025284373169870123248135415951,159522613688678429739258135161049983121,168827209659172840849584784583012853907,303474179122051077823408276,421296777559745039771066180614585395501473909784821640088070826133,1897354726405950490716182252401223186872988101294972667092244555339313276305451158,307100955878227854523050136,276871759909884330202278042,166173459780907564964841488102499428507,24339961226686310358480019850045598,70455412472758985807693058785398696095,309521760131525973862295713,28272909951363324824255492569122368855895510283302484707336524259107186850,28272909951363927426022089690475697091680138219278430533459192806420424872,1633476332651858685976300285975516305860777,307098446130153936842041514,275656339322847180016232619,37488107697127641098412,1897311298298370013863238476570382316118421856710327079234440423149910832594430126,28272909938199691007559985350693190912108325756564686615298449448379525298,183777976041308259002788019,2416730996874286876269943761076,100622078070474570892311026507031310892021072477403716532088919395767473009783697665981798664603117753,1897311298298370013863238476570382316118421856710327079234440423149910834473543866,29856974723800339592255804840257723,3783299521305122776650426034366,24339961177118580614634365438306495,33507798548936882687172607150041286,2080014525801965701908995551081076813113544,309522350157131355680286921,23041778061239888141703923252996299,302266581756288502347180236,3451189146832566664204020371490255198141992204505803867719282459158733,28272990834496746754295590284900775790833832440108683683964376291679840462,28272950386345807541967917897060907794174849183176514488495905647413340367,1897366487975846567654035431359272607464705491632083703528327286806881408339847377,309522350535479910310226130,37339579102378276301012,15543233682905723334989787695250549534927204755330322153090028027248508228350096877785,23041778053987071111786897221495003,100622078070474570892311026506258220936430278850445227179999521858565638312480051748135008909259909341,307094018965593046283659486,2535592586410618588272556222687,14006555826428095419675884380261923514299492576,252573928345834637301749856926650247397,588075060921531483399199931770689956391144,3451268139488723776242808302998689960896337639449869080398888610736361,25152703707364066454586232329152747,421299188530733865777088718220911877533252734509289857571949029613,84416119897888222538150001747999336688,24339961226686310160317237124540657,3451291182176098245332233183381820765204741339850203409946632407394547,51428221532992371429392688127395776311761472836001425238436088,24340010744287881575528233358895354,29856974723799011120373950611499259,167502525319324692124102191981284436222,25475944480814817207829395441789184,170160981320802880477821166983538059524,114733454310287781233566183637665365503833002551558,309522645467177119419148551,379619974628471217819822344,388082455365773622042765577,213349856354515998466567698872810678544,323298781699073499511557004450059901160775124024994066,85080734143383199721626390246577940756,3525789855851890149130914539798,29856974723799454148540266781780248,3525801946881189971848659773721,25962752021863400147132925537659162,3179108607999863956860702337307,19797890041791246993900453969013020,23285474029140240721545706242746656,28558900509164714061609924083755298,2971186667128732985183248460068,36454045257665012640037,1897351107682386882220286241399950538949512487296294084648335353245911104059517232,2416686261453242204630790318386,309522645665370679878854963,3109856503562993133414639053109,274495966981184685871136544758338824503,220049883060782391560120632,28272963854800810794402768191063626994500689090790739467026224723604187454,4103816290599479792122311665905450514641463662,3451292825471924943259660921884963530209863959755283831293694079576547,1897311298298370013863238427551477826633589215143253478345357576321616889173027313,2535573241236033225218302421490,231612340970099140989445610814496049662612015659658642780600043840537159969268,31584104822205691111925,127329866640122734318463521405566995667682406482568307438698065061804736693765434839575033,153711128316747609693027924006391418869636401148240637942127677280856199081274152237550283112016680095292447984797921818013109939610182691327]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 171288375689288482597279976275957629630032799188092836939351245342220211537608667301595858091780894459327132001432148472883019027496560353616943330491850849619533951615628042586076073585429382700445097463902355157744416270817047064027028422953046543443328776942458987237698145526113260346130204390075035736815640341982292190339240327052426907341061097424284162469129296235849942658963793655859911973343516515929775751005967361713135600987293607676838770740728346577733548730110764817215643060748779425499591617391317883339001190238997651631629404987161264761622539723797790208235740262490727205896619184360927128660654593073737384133116461993809608481593511183647000150144012719831252699374282859205173515693609682182098108518629085934726044272804495435588149349352992866321215962415362675148522213103412590189203889089743505955621723722573283852176337738790480307649537961090411325093097690375855281212113205659617234563443051032176905484078087102172405911410302037579234058670240409650736433993769205996685650555050830580182048396872064291089552870796162672242140384902577559591884954862255586140506435735858603995305912144456794643382478565831424450366678123306096178093836355827349547762259948857090662268008058129868133280020840034713748560205583732644509280828238139326340913943989181911887212236189343342400894184392889970340864122206860289476265417522254012324273450738170167181820984672904103335897506139817739521201527289237639338796124417064402408155961337057102749088671542762824619451133422283123756409786303053417960211104789738481265147747874593891331314462881615831298618398289054655054775157465777959678402079051365619866632697834150724200827360478708154454862081435120090220523819128866046894568266797043161262056345478058095681893325756874335949269442426358702836765354343342314467002721872332616001730236055820589336937882199921861124708974781341834508894423537965513881524217173633796063474741281896716813884897046571801475502112723540545020979104247878525591787607360395366227804332582058247766681902631956609286575001771840413622614729994853058285268228382438553595933630373466896192924720322193433803570780642103332190668387731514675524518400088055855153143820458028555239486057874350775579593314081914452273467583621303449888287591627680145767790497737013489913203951732206914893889098427999817439422983590704301328303691622502966561444349308677794544148124908138091745496019199807911238171454363307380479210678395127626961910240654681096833185918613612906586833846004965902889935706593875738183462097977126858745131213478119167491025270643261396122490403745389276400776153357161124640011310305062113847085793053010283001754352538749624601691147470032340671811628028341164042718332916635051229628963462878384692631467594724858647834138805719152822776536175171031302170927524828377716150303793001975588457495607193463855257842038395790056174991780799205064070756500829707150948428747917139613396746614577107139532891854403098355778396663773623490763603070984315984912586093986381027806412776080486628643192780621329381378795267929465363386277475482318870083165971368429202512458663834411514559372982105333275261101406356248704794007725272029657318456676518010109173078463150609642429335668084183409812981312801757181830264895149239618493909855447824152855399251653307385537945500246352739127570840903530907084700793429640188015412868168828751328904776298121471738034099333174144636551542227687707943198231744463500575507928140645023607190117624026243030)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [33507134947786305012361049418803757,3451282950033953270277768686230477956116503417936642037763783774874270,691536856232048340511687632346929394363039,309522350283232149005576864,18421112516685000550003337393577570259191179942,421299188236494721930838057416109248320393371254491946112697412271,24015403004543193405104728184105747,1611755414727234872059421899379363935595285,6277676487720903777036387953482028398063697745246975601503,27585225986601521151314490605480800,1897368297227267863955256345809148876284723612714585854806806050276675235812911969,5709518951538156872677786492638446969074658147,26043881735236867899202532417645414,500954137036049502311660617508715479313257,10385851581424081560102206551403370,642517583201160738647703952827387229186925,309522645665315703492356974,696981373615817339209939120385329359104882,1267801728500530170732697529204,22717259503954093588206726867987317,3070159005391055660314035694454,1897365576944492942434513044811676176738802678847678108799176936386522202425666424,379621450331966111025310588,23204007592448571530990749651610493,64472426158248702742460201314458151816,528174730681709599561269216942865997507470,159656301661697172379031282476199131111516006499580277164185854430627964650520058993519518,281709381649680333206662047,51428221643739850027584939987209174612068761093080734734658464,3109858921119466405711731141537,85080734083956028926662957472991423394,295010370147117773814410147,277154422952923298767151708064971566000,25962722369331634563323470496050097,766317930629993126208517023389662562436894024381213649,2832502324618123503888059149268,3451289532052403234461283495740142689272415696097882805065274555804634,51428221664691937500360764222577200373889394462868183670762459,421299990798249559313346444735366971849959048584479332274768096221,3451289534463104617817115845947140121841386116553796607309675041303518,47375814720003722128351,23204334450932379989894637319302112,309522350517454505678580705,290177175950145438522715106,51427633054701755657094900911859811267633338247461476349422563,51426725808363923912864951552617059808146748879708919702662116,51426725787409643429271665979940214794944731578593795155864549,28272734626135515561709017518958702375362519793880204841190762122581027814,304677644146914148392283111,28272141500725614790280619810159699623336338934502434464099108768986344424,290170534095339431124184041,28272734626135515561709017518691093432980152316181776221918981784509262826,275659882268902548737272811,34535439787401395219436,34535655960183509003245,232139881090491989481663470,30107896891158667111407,28272734626134310333640926653111490785440560971610673819228012501806263280,421296776922161041333732269808511277161348957088507930173154175985,421297580391183170828869959114478632740601949679128099113659182066,51426725787409643429309792891157311429385167928407346419510259,421297581494720642573265506756008959819833570226278967736410221556,421297580391183170828870029900521706272619387362017383752989060085,421287737650459803357945953258453996932823653269795051506362133494,421297580391183170828870062567628930682711879845979697202737359863,421296375187664942728483468058184572139438835201132703030216403960,421296776922161041333464579188391638690032428212551813258609077241,421297581494648806844787418215773412302935899483296839340057865210,421297581494738601505385028891067846699057987912024499835498310651,51428221532992005830970442280218099964535161783368048408701948,28272990745628853615389705107460353462976668321757188850579981825204988925,51428221571904121549496399751661657714398018110952338382302206,421299990798270513594231647450449718399412582524953485389633334271]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 332056561925714491317964740945380187306824410822787488407445437247023417193785966655697204241596922953929463773004186154203797884940012105054598975261013008891143454848688950652083950735946660486479878865992591038236420219195480195463362996673106773487330953682246573266051474376952637190608135158186203952547754883690907302127624357841418883438920256043460774617449576214179172590311944830825537274115268943943870900122690191827728844833564623428212048450473665494603761487761719851117383914538709142919076082776927740450285701017674663699359279504022513031793229773880620912008248591258541537405484286475038097665992453285065871035806270949274855408990832774924755814688089523590788113131272692359038312108592725260554535569822260844264595171083402720740996958028104134639038713708693677311358652912091626176053606264442524549827712347472393500082096545764036604067623044432757746833568736793249055359875705125527194736182796115023951763003012084907552829301439329360854381850127373236633372839859576206326088040873060810260673843188795361295190547027277072909350359267837171907263038310836146016495317041762696143834925005611864749785082079756899596694277930592421121403136975277433951641628284034795157139382335123043365731751778999094489919984267086811060348705885118251324041253965578283422199659944387292278912440957855336117367203484721315722870694225599811818833135317494889543335496159021150804785176024940353930012214780202318318819273564444868848261556646346527082378835300766370713776774856840439778917268513521821635919574099579996906729640694991538048891912985791418334086733388599592696480925200732799778557941118039863727942036261054676886120227668472886625729271194980087079902609463099187611386151708078036915576077288642340927456540696970331258090013962427483506926293590225603094115579267410671856419198535535456459807888460045938082690490985122638397924862415452490752216535831855909541509919186465249326849029671329780822857359327341021601608107470775450172524300868253166137883484844305599131645907488595264775344872583539629950094759484677217596684172565465081347894718921802308458499742527895005792377738805783770319173733319077560163099603388933608292916122033372863897109090950156845778480366471285148830367277844122353745900198246717531431723805239120165889947956334591319551349249281442438118964691101437463329728370050149416955900733360249141925694221825217872955754253583785871495100521400757939362641463917674937275865347391492815322666120969274288354978950888424452422200152654586833375383770172213234276608897909377161918725201285807287469071071029707223529566723257061778951470016100067515494151403530004265268633017487102379033585097194936739356335312544018885966737253452694459829645152965130982662099637598635525036957239800404207325064178010722559082989614101004685767788239183720086754830212612018336613455599459439981067415210396655442753990455304072984598746423478525643331231576511533821783828022126104143972065525808851514595262152963764042802492818457575975890957123636831793598539745519632884121006422810560248)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [421287737773062441244072034622279973457118892134078178742743510016,421287737773062441243893585104548762591863283075947240584364600321,421287737650459802627016766750350141967773896364399325975929596930,421296375187649976586074181337194069378132183664668891028921428995,51428221679657714266629210104982933060904132584144932910836740,421290349169984005371693329094369777260206698298466323250883243013,421287737650459795683724230883558409975045411965621670636304641030,421290349169984005371693307310981382337005373150876219376596331527,51428221661698782147107075046096053836486446838612833822747656,231605383093062745832914889017757829133077873810748547386946720021208849591305,19797890003100454867122787192318986,3451250039340131558687785266426010922776117289660664258598636687895563,3451261551041908532037778948347418113284278110008139279708194564123660,5284570834499175859550417566037103806687756247202562406836110988585997,5351970701167052459037085103754652883371849108258913838038870014209038,646734717753021384209930550949603090142123664666419432043560709135,659898754211591032547170304410061894181985551591488070950349581328,673062790670160680884410057870520698221847438516556709857138453521,231610794817169297025887680958394814478316650474172954804287041421720064797714,3451269787604481784744998634906154329767298152878836199202251191790611,3451269787604481784744998634906156992685479260262907805087029070310420,231611788668641592778092777968092913077263756163472296897635094704664605535253,231605383093062745832914900991840743806943554136478443493109474937897339726870,1897367392600842696579805694555161766994596575940444648775002186345546207594458135,231605383093062745832914900991840743747049869630908065208659674057167155407896,3451287879114703068692181904820271562300871050168751901453394197261337,231605383093062745832914900996225783991274847694729989347062266948312802176026,28272721146162182108991758437309379819501159989235154706070704471285869595,28272977346295086604477710343506515391930982187910659570082112206422322204,28272963785682588199260975188014151933869079975263396860755946419803565085,1897311298298370013864243548538701117493978886897236878883811311634927310183771166,35422018535405177449504,28272802100057120621712299980090817341712516038635172834889648424239410209,3451250032510031809510814022790704777442278278406484696007959171214370,3451292824266819489780033632131760448775934673897625166417144077790244,28272802101705035757739395084638651620160542386989719541970971351032179750,28272963828466108448658291827741956487969762057373790324686373077147102247,231605383093062745832914900982705511036404880436292447939079979896647457057832,231605383093062745832914900991841056028272680547456832044797555628100041747497,3451268133060015214219676045190078214989782580189765037314601412111402,100622078070474570892311026506920882950472021673241863203795828425691594803129853079614143636322561067,79750578122840113327459769003885802265877282521993111073336364,28272802096759683068304917707584947431439528785883456918169718636619410477,1897354721436207828822931155320340985941221941048497311415245829131832211813608494,34978161645170424458288,34977837320018503052337,1897311298298370013863239016107597790481353884741719629174155281658310855442213938,28272141490852385965931994749445270871949816543118397926109410656849931315,35418919665189675904052,231605383093062745832914853096970497573049543055459848539360403216541849627701,1897311298298370013863239040612559205844684173093767114491972273651960884161850422,12282968514462227892127810852814724235404086773735989645996035383125688270566412566911011829754935,2525695109101831875172808469561,3169277630613869799247730158659,25962128096456822802554303413791812,766317930629993126208517162046200960309268325572979999,92816059547863381310082895799234835744239026580772,1897311298298370013864846150317271591501642593696839195276796320384438341204880693,696969406425897053925368457537443566366032,17243083729801643874424087661927676412297006279414406813907668457093181314416314756436,24339485793635942417332294083849558,188757272183365692984840652549662322068,3109777922941762106782305299875,680645826161727554313344897034982282669477,15543233665716178480964707378894908894077420683669439681876674070922485203727547280858,15543233674762987713670704037235039290910062651184570796505733640296924130096488295899,421300191665505091687131067158359122792883601056992455569737428447,421300191665523050985741052237568947850779982285118912314093776370,25962752094399687247816815367073267,28272977265655720784722694587612396517337740827435394760843706928938790399]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 7150136914769979832282779126030413725742782573180340344965683244527936478085770689726681232397048283379747190657603755493658095131743235641421617121046159843657158703260853045710505152045118307916313614735933372898994675194364264978574047333437597665435943896355419210649522697939572902792542984905834233692355442011572921102585283835349773338230508581797714817248950557376733485697628799012389820456741787318100174250902391871055646732713499377003554637364871936325507105839410518004740642874703690985701023477273147943659259166078557538424262872159043854658031885940963512465991378917244075817811146808819284155079886668741077835584866873504123237040855442171330935014610298583629351953538533539923606907885419501755872083039407566222480818484823687530135938832414427318689913985956213629066017176970349269450911674376649911040171509488482612308867166697122725656900734326673197146493507077818315084478782342052468687496875464888435086400666667376720251442757644046572215456868750125162358873191409182642775127680714437115876885915489705568791364681954199680619369734699301535696983455941036266419754941357747829556601651693407637378714714884420104551552548163642877183945274562841313372249958447396546342760189545395817651489165791684296392442833915130179710506132871139558322533589463860127931770811584138237579321725476891675266346870356037020319711370476708073552307940137751257256404756456030904559552497601808884137626173000503053326158605248954167816140381070288264916751361358926884820340261117395424943091940796152158774087585591863027488749918828295313455240614870815373962620181298004577479189779550913491107730065003468451811962576446203803697372414953744546287412723971166962876158705367376027987921908455353115018567251457975129394724261869733143813469956930917948611899825288965956126543055982965951333004466376561934935772418881006544450064381048590027525068815030564597917043585734970172554034138315471104600779016206994477460872903176729412816155800407292144401401368475430540125766445162740186728015391117462893473290305981232043005798953201434043959953970614940088369534162068338867762496856507910384266130855799109567995254372608323140665779757911243316349060271698425350474161027145708621339888972367397211836410481021531996179138506526917159182764565882739134793363741706047287102987167279414529552312795126075233852807657050662855627575646184110117997665287787787759425377924470601186922372891968790116577423623994073576687562272641881764036506650617239265017118135426721164314713607780828162464058524855240828325803211046425349144484263495465214830299518817259074448717732064131088150075164904310604664696972825591136119389749018309459683536818386454018773960651040779423804261656325856668260499608336032106410499613096600796826375498993939939212158506814133749668840256303781971601554644845016332840765611940754893786307598750794341648380032564215755687977812621348370515411225032740275992923119685734222776990768809821368478700525081384554403751341891740310679632701682080121578986925907636022786158097222972723294123232564701565760309335764624901677002996318643897383824766)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [51428246052918102012589241596479385106553173957143600584109570,28272977334774144369785525440788241795337810679813663514131357675520175619,1393958759223435822679073894143108028837382,28272141490852385965931993288300483579836410940014759496014769879615942151,28272141490852385965931993287676024598664530960770339733385032653701525000,231605383093062745832914900991840654544069075508425406214206671078098637598217,12683466083697398532576877422788929935109904038795452823559793399129550785480002849272005613432330,645089213195700178167775581791638648217884409767910696482235133451,653316735982306208378550427704425400742798089096078595798978178572,671417286112839474842255088715215036847345755047714540369166118413,651671231424985002336395458524526830787552924660111582008982810126,659898754211591032547170304437313583312466603988279481325725855247,646734717753021384209930550976854779272604717063210842418936983056,5338490727833477139139751596249264663313630359903670647733774380346897,5500250407836380977907753909838732106149455246000270028833262593289746,28272141490852385965931994749980548650399057068893539614453852060761861651,28272141490852385965931987441669475275052858146031009606122716977011240468,28272141490852385965931994749980488756714551498515255164652971330577542677,28272141490852385965931994750515842772372255632586220565986907382713593366,79549710867307739543017025740647449101466040046856982349393431,231605383093062745833037542546228163756589219105100698808033588819455621639704,25560134924643046459298033950810126818158122895468375484088437194894022195643503128089,231605383093062745833037542547689977604338943503298176733470601070157625208346,159656301661697172379031280829288454066499997960319250081308890664011781709245698727128604,1499405701802933211999901173395573448901639346321582353024341839157480465749775771449458339357,28272141490852385965931994749980597658371134468408499144673497560419839518,12282968514462227892127810852895615594540041708159407129369606632000074774015046956289251643141663,28272141490852385965931993288300445464223388270075592521561398219460881952,28272141490852385965931993287363781496783954564722811454110447208377921057,855663428333468635896515909683608686988043887288479271593924422044260388300087467057882750447343381556770,231605383093062745832914918958446995908368393646663534536835360984900169543203,3451189146832566646231932952742360696739021175784118420846742354701860,1499405701802933211999901173395573448901630369413774878151451360022279714272032443919963696677,1499385804988064928238258160755504830062703378161843367399110188888415757263169042310312668711,28272141490852385965931988903349518567544021235815343072543635970763927080,231605383093062745832914921949775293682212423473360227751337181404129490021929,1499385804988064928238258160743984892017100436247069048583499358234485854234961718995288239658,156175039006828665883943601801251372795174761593915298562757319127187099421851220710338091,28272141490852385965931987441357232173172281749989525218076441729179102764,2379064286674516981527675427141772673615871231136409824878195073817828316473339438,231612340767889665748932074259205829823295450610692577436931865430814264045104,35421009621313155247666,28272963864676248741633647853223868639755426985909590829102642554225995316,304676167236186241732947509,304676167236186241733865014,165508683375167337294772764128053964347,1355839822887437019949258499388484027493951,5709682307680071572573655565376275480350862912,24015492190628864552934718363151937,696982702843813119293798148591810379394626,85080896363045947382709650666074058309,51428246052918102012589223651414119478829966188469084664639046,3109777922941762106782305398343,353932878367456156263132987565876517219920,691496974280413297620402291775174670593640,162184314865784846490311425783475121776,2535607095586705468466754137733,208713946784002256839533280177427558023,3109834742898240070094595468938,664272391165903886098524758687232152710795,51428221532989448158367485929285271696574736132633456127422092,274490611761449387114373332245171973780,25151356602514042871755054764568252,51427216215914640135276405512984066860282670779557214159810288,6277736354481767594638232769971584488938612688392259809074,301050276248127121098682164,4543804501660824444815410620575543,309522350373323924171304761,3451291182377872768156719597077547420973017924041499844873497531559913,37340443892466804994030,1499385804988064928238258160743984892017106424019500238859025799881170046257101752009306845167,9879983129889312555255398593155499741062361667095538086647025603076736116540711693172507603972085,28272977366039534403327783359096240707631066140411664508374058517882908662,4090256657201417730233872265207,305894982618669680356896760,51428221643739850027584939987209174612068761183152727282069497,284086705023462555472706100957237704961571391367038186900492468261250722082815]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 237937227568629406047861483386700897794773701832490238111785924975787736717900387272853724238882596466028821841514082588241491961884787545344476610605340771030610998027145662097301574220916117200510705238835225890872327395502355531763221345911674150766570097593378136169413043544840683102493701373115460201633771910566867183464323318422487346036026641607799314258095737684960660574537563070028880307602665216123489466751025190501470791366651376867591528469937127303488553359271116444894701698765702479668710977493124258125696235324753991644108680871240144428532031266871769500947576926663933582241359022553077561912566012397699880898373202539568229149919623576202264994663212833276781007484919737856521006859506855574305848821466175573944198104505205119353788636723936306630115870178686455286662040626057987485227716715133662551171060110360384296497916439249250176210584914879410170343532875956049312163187766825917586421511844959319532039209598091023689549908915067367281792565993918966034620166002713657417571897188846947006473357023653573996689360413386057344777756836572248037893488986379485265169610836217916814615705282228227750132274587454724363193401408458224895523635711563524229790901104745338002811421638566683086833910266074166046838336771513190663329975649360541901646106732640751121885365633170985529757232676902288751450725495254351782686345052107912547556528206262987524639047556023335392261352752177953050839697466156745317050251380166777216463761220824971222103754234183940660998801373812463168292293781119692174153018980356107242947076042300076839396619418866530828375188684868061548566854277631363490200675990197101811686688548720327357868634698051607073777101012298503244373025470390411701106171861219957924735912366534027371562887640842865793719848108368260428585837539351830000014480706080336627509380184607146654769446996358042279781441741921459551668276657744052159001209131614706665345123718972338636467070681904113621294439696701075942031326107487708966965398327672473680538433972173350561639950113677142316674566969786460035743894039762232360076162898606448707999126378296807262731565378565701522514835780839362431081658044941693242821375321484190794088305605336698988915419208940952573759377705049082723621334357781131636806908241607611597192314197367257947549165317703187522398202092512128804619414964768281851802443404711590550543605265921841727039374987380063132223952036804070072921277711205295902831595482293994320216233632543192386724234468272117953117035528437127811315434626689111660937713016931387814602641474322857882157503783758377884011781949999717874866762253864943099342049295219520604191777796956670002679965367096666866234777779769771056491998452502553470911090830114978630913661326162526520258906557354277991597161976108191940286833814888404636487887362183395653479224644450514917335227828306645399260275431306397096343515627361568981354309529257357152838713012884229472001368555177531829490811374070769424877261025259959197347784901719894281995768477155156933272235646650781316716154673077102890226310420417183820503384814816477959229746970059462981577)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [421300193161361421894130810184146340482073178736054294069606527099,19489294636437643112674715491937542494414883028398066844494975682835892461033533255816,309522350427393520863948937,77103905656923706592079835640368345228,231605383093062745833013022616477915714251139038397054838662125236852964110478,3451189146832566646231932952802254381244591554068568221727472539021456,15543137330317208885504163939756368441894806787430319944602096122336506052366459383954,421299188138415007315421170481174389545666266649439075980905722004,2535592586705766480248910164117,4576211408288329887,1897363773104782256248874218489145075129826695248022540990564846106502754156327072,84416120086055108509473751534601679010,309522645665364093011079365,208709404068982142000936772002244374726,2535609513290716693142194073800,2535592584787070889605378650314,104453905574472516787319558222289236090432131051900869198579456320990306823525229723064902876564205776,28272909920096729562591267353136529388267293243835411241816380818045448401,603951599262670027113901352230363666143053584556737765971873149138,25962128096456822802563102191661267,270826243224102915472863444,309522350517454505409950068,309522645521207120807571829,3783299521305050683868794794393,24339891873029890508270741239017883,3451258265255465133110681412901279234346094301693027670044557683110300,231612009335765562658332890685546353704646611652546842589635657994818737320363,297431321127621364546646456,1328613909814428330285396546129670698348986,3451274715078391627601446347246775369638827788213259293922285029601723,2436561008569273250905637695933,85080896432375421300950260505774436799,421299188530733865777088821668746804955352878711478447411003568602,9345986340070976528834655675547758848252918214264382630876128898031267535574816417331868099424732,3070215825937757376390993588702,24339961177118580614623372737950175,2535592586705766436268445053409,309521760167592153471824355,15543233679286889316423840890394965223682268093194102611527808979909767930040898466295,15543085437365182593389068536979954111207354560944498242282201160449128264279427822075,35125771635355363291645,127328955902895574921484915685902947933667555939568211069848408541247663275884770266886655]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 33561580738119647065062740982422134653169057032365180104103751781109632727115697780895751858603794691135382752836069832431369765436814742635404973505244819029053778591135786759572238981228928234290779298916261500373496030286991774152087859423928846351168383705332089594721894428352374654757985065138793888913115230026947091526966727890742260924511569712067695483344840970402060807917401611712976144766219859670758155281409943752100135000423892171260701020319439022329574497778471263729518975495067438982122616475465609372531490645539664626917598902198660206378695729431182045160492985807504193503544193309024429110379135705873004952131392964423054658654357432271565925284520617458980127435412192969892046944710774203948061177526072692929654005885036992235499742240540577303975094365311950193635206786683165288199800823799067896907662263651742632118838624536031104278883232581166683207308926684853507840221012923886764303159817882255845061489410923689335922906898478446435020187739852840756881533091863650410451713800408391749551989586947981173770982278194565774406835911225086783539497439681566317742241730012421966692291803386863381630057352796928666908477433076719335809850547616480259706524720152888347752045113700619975992561603063696135850243483966059541652096544208262996041688499126027270425377905300425403976350769646999551338109063365132345150399738759915482738274213001337180013779441030989683386446562045373700719267678271491930080612227156336268557095758862043430730898588445502540286809298312604748229265060503953550735083312043319279597793469837063870724050546486821464538629779944787640764401671059918506884541393041089256566583403285037423480675125339791139157964558664631765094992782189809249036673490339973352116456652925290389189635652806218316352929241979582638400639012866666789852757086277813336554831557789824561427762730424480777644655412276685037352660893852192696164532915957257886113546432918378233274515660946904308743330014699494612532546658008501102662051221354534138467361032866572061743701205113761244561883074720254090585783521027919241285627450594191051468667605231219382500705757252820133327073509761077382497427355494795728145683871719248228182125081250000963185425871407185707268821910518893079655168238258737293192396738696799843536465116070049840474925750792679532806463707159027044561528457460699435318785944095201647417660238894634947282970754885004032689444789525222170224343887904870478379281975124873178365706212891715004819014856986350533096778651615152329218874514821062562117974105183805674257257761010240356063358246508729173864433003769207479891127879291344779839696169854514592751238057972093899939391872480942854790693100653363411514406420345098794379976795412064271463002443580067791820616024566854492591322738582783826628173780125569928327218686106403722522473710905712325644540504623340138303716877734352375856832027735320504397765044728009543989847891167808127396524004366439958556)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [15543241093599986824708530806962200052669705721257429007084200834995616859847813673497,231611678281143254536114855089731762111645426638568869992113482143479257543299,85080734083975371739830841334800855684,421295371390864625917745179696144522525294702808191939872048460421,421295371390864625917745179696143386710356898314648198825976443526,421295371390864625917745179700797550677287639823490526684075963015,421298987393824974205927543525970264862426145121510317137628934793,3451251682433963015518168512070819251597203667694390630949471583482506,3451289529842054250991625614210465417616353554261014103788625547145867,37487819466751489389196,3451282951440391968683864064316862125759236384507526136504518806778509,309522645737445873887752846,3451292825472072173581985916345690425581453515614415007136392940532367,37783489987423336542864,309522645737445874961625745,302267762221753456221336210,276876482852898336198144659,280504588657459513487667860,379611415068972046080717461,309522350535453520957977238,4090307440055771812398194143895,3109856504005696967994166817432,3070233959382329738054484144793,10385237513598046985390305850471066,20203548137384151657264068176786075,33507134947786305012396238086386332,10304702121462621992774577547031197,10304702140805435106608647832384158,231612230542095055734839562323628145374192222108061836950305767127799460442783,64474454428919628852693996208845959840,85079273245348761317871070309357367969,183030493772957144560334246492188910936613121939669329210832302820203580934385312662991522,2535609513881102610678624531109,244588336937356662952553453684469838503,109625290238385477457649492281969434623558860059307,10142323978210235342823097411908268,10142323978210678118726260724511406,2773053392567967126222205530799,1897368297227267863955256419368934837847388813915243158021646863976153100625818289,5174360963117194438887455758878790776087786165,28272141490852385965931987441357232173172281749989525218076446129104663222,696981372966463275720961035451447728976572,691536851607124102752367858209905695306433,4326823742584786023537666192282773117016519506,1257864355311818869322107761494,3070244839714706269717056500567,3451282942601031105072959313717407442767167426750267296028924901765989,231605383093062745832914853096239256105320622775115484056300263722932920005485,2080014540567569833150925644613477519569774,3451282942601031105072959313684731029972874652140078637197414181548923,28272909865787646812757682697705316597536247637684045097625865572886426602,231611678281121854941296707752676108647644958463907457013547671182866587235311,8544962683096966565136745955388626288465955853874477627688232809650190019472896045893261680325631]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 17847732937302131426329113457192883236023275381112618338736030477643478239852422239235732775318770843228841783191279999051012657398522334935654300121676677648734352073627208507078574264513012061904064549651595633731421752153478262449188979188301925540791543079904741161187635560073659775747294294117772180666363592130554855353992396132484216803158395007186826835906422418633257348497411841212974573735565733960180024590271698924609097496025148004811359929657046099436876265135028348676823621283972709281229531438038179132853645654371071936642990788182840266926433150726817139301030646043144783908928021102795357898200391325317258723450464262599985396750191208435755763072696981108112824875747145009835941876179752262070768848641055321660987396638615215359482990368632358560645149009754067820767764781909619554466702165406544620556975660570552307602213547503132490449922773708586163657492669654019732736358634404989301036356791776839797315481834849965135636386311658846215563725819686866835643966327752018972998175861732676006450690619409346378916720652445120232599767536607888208967294534666104659105857244991749865105633977321336268841427846231338516951558064335841467503628052392516114439724312046515077154704585089962328086343069915287606451899848913806001104201288995884548152370915557555997369682629925108129626672705314157748732562261252056497973616732776426148136027851157634346755666686456810105751260774739783881813124407487106657443081531691863385261202625032494164187708035478884648293099020900660954693917854755164877084426253378062770308450331125246988192059665883549343867470767577765826675277211531921025202284941200748973622983296766934168684035518663595760685766117215763682801502587250859337517958319695262187833264123298960835068289701178175607709240580547562566942572008515690012119460129050704763523955007701381947826530580765625414123325076014299989835504112148492392651162514795115265609735688765862573921261988403968313734599175416308299375356997685949840639494943458491476923014800700019660927174647578876587893439080445418037925653037841269372941867795819414120352766934116942684707975349804948558180593811152385800456987664020262307615831268055706813897270216696306840002297649844826391568318441357854825130955665643200858350002057173607314764995002134824058351410217481409694316787122734827672918505534481976224275226321707111397600466921790438413799255939222724696152638090484985986153464837954923360987090904907190636150259085813187111510009507046780342764379735241113224654584000871099300721711464144220246009722024770291723466989810176316116502083286845565756818537870934281580374212043653087739987226149575346871309443897446960118735852862858703960179360347275994148228295774257923091281690409188975868344588644774021494526950526376108172951743340953304182482059388036208880158489265291340427975008287527540580451737216533434556767778380632402160675218828214777731670333007642048584443274077892621915468015569285537054518983570205119080980338660349207202652052335334274893520)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [10385831735697826784416850179437617,25962603507745050016952017342149694,421299187329227429818476478721280643307212704833997723341322892409,51426725787409643295467203429712548909530159420838267809870970,3070159005391055660314035795067,231605383093062745832914889017758096763800986603965436492471025480195196990589,3783299521305122719464814523519,15543196607723500108079551457147373764823322002969999474120992599970096983113120789636,23204007592448571512971953095619717,28272141490852385965931988903349518567544021235815343072543635972643533959,64474454428919628852694000607966311560,64474454428924465145944010310200112266,20771604168764290551527236701271181,309521760131561158234911886,85080896402656397139494066352808703120,51427657640486404530974753380876749448285722307654913220326548,270826244305052593585829016,36454819997761696740507,3451279657216959795229679936200072670509947915947545596186549776463010,11419359168845833832228054755657261268648506537,309520579377813059704206507,2535573241236033231804097737901,149212513697091652893768242097262613801563717731917483692070315350474952689284887591072943,2466275196732194972976966972599,2535599838342042629388156318908,180778902095102863249432230046055281853,51428123617904954418559437142250838876574814004774602019878079,1556422812325430538653774640030967820478310025016376663072394866720684341841169691169933669591,421300193161250671492261592734076506016634099077552902933006169305,231605383093062745833062062475978545723191178225778424682661941388720292672731,421299991999890700417128399163469253154449152833910978385665766624,24339961197672090489566136931366113,2931576218994883743416842466531,24015472386006087626070777938883812,309521760077504773130826981,301056327482821820817913062,231605383093062745832914918958446995821246802550965899826715376263052468860135,51427755732175102862513775923929276902517980686999788295468264,28272963785682186464749910440088351068348434768023180523697335908701222124,3451282950234845111591137099750780641174677470606662563689587436074221,51426725787409643429271674619922187396897905453339686978106628,85078461948960988030855354577700205854,3451289535065804485080940356552538594556318526659178407935562006574370,28272141490852385965931994750114429358133197863366911952345114042174190883,231612341010570326179166250654345054469205199944106607713679750722200322094387,20771693319792145966167121294964088,3451289536070140726824944995120504387434540421328747242688886340498812,43204697066339862825089473821664916861,51428221640746694674331250810728374705130811231020682832688513,43204940484966876809023267388385047940,3451274715078391627601446347279442479135412457186013766757108727854471,3169280050826692269940902638985,159656301661697172379031282476199131183354292739349507371622932408063343823766549884089747,7009650814386033292823497997811876635674973302456261692711081357699925965156163011531862591781371705878820245,3451289535467244658225887872744426309950608016538718975444728719259041,309522350265237533114414498,3451291182376965515830750224653955389625712330082858728187320656115107,70000167621521997368707093271870723491300625092935363635273238336341162124834294918475083944689579482,38483164254968790579604544916917556203366072933113390003423844663246822806175018183026846825060900959253483664895]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 15244913172997332941555027478406284640972554150421047846546854535035392980142086323606483334618160194005618343746098441326322801738447862650384570577095159676940347470633114557051622609392114749142328443910332578100476434242292021455626273050616948381459135733385627167657609553952685177873150551349395159259260228827880399593022506039521443810491722032792812945623704378424200586176790875596973717888851059986508124139970515460884949609617411677196570256707742840908948026298572496075124206930045989321007990838992596908124686984577669125135803430013743403565351668273328487130340687333725887080975138161709595215364183445620283996867861544556989010686322484798633656737302781717573940720550203084649542297511610088807675734391251915033012308209992486074718607018885504974973596713184560421240412026824568316629610089686247273523648316645481868696964784306854063639662840574523210755314891214446925028556231091013726188403243399558574430128968865070743292096915435799645437729365948425939209753938421401830679326762817991397382899370723304673549585304824607131230353748520355533517376111015445356359962964362144204915411849708227351791923635026197101251613623740802203322564259570165707618200166836342508560421117077036028462635967587062714590368891833065397437032882540872584735261139497782621596768389479812123454361349772099935903094830687576815775755445217985378695030573629504133578973860887235338558661723894284005781324462118311759166897696191434006521616436679740167482594376952048246921914382710192696060374252480086033077574819465164521649599491422358007414498707841802086526488174000687840864906244503474574977845893265373818552826112696722964626295333244304013096816042322404091255417756393690691353105115155293416208799454787722370700572391495963283213961412011251238827231075946058200305527791299527348964019441503941003075446267422713677347643487615660268947214944104621880155245344183701622214397371235880481912655980232441445224379965937783651450247701846539611309582574915031591190877676983272773505577644902660380592204068556982651059686249245541480301229760446311093081662379937888114606101687231155340949438345948673365827456671917563161304406225176738854601788327628376786430053000768462131239977050340136644398207126872251156825729580213551349787079795438207277799115226128225816121321574974572655186901209878875667029940949401500209653929654517008038182543324668800404113310177664515368422582616485545571667688065216680098774637392331193836712247201165019881000780146504642117913197432831623104001389511793048186249968181929346845819744474611973919286705646367458080734872882202214867322728314627611553010572570615139604548774209088998219250267790190924738288973081287554405511987803119470752253444782720422277568208667308619093141597207139695210754200118905921484072699876913855668111234756253554555121347044072858289573362703183740902078452041949509988723237063405170402423332183012805642882262546679121026708781155282986243600096479115654852644368)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [421297581494687717864379716175067667207922137802412158888082060861,253903155925700714194310552922809448012,1393956765138023519500501265801823294076495,29856974723799011426673701659522642,1556422812325430538653774640030967820478324993351172248372556025671475364659649955182203024979,421299188530856596839075976094814239783313447225634045933923513941,421299991901787040558885482715123194244530141501317631767131108950,84416120086082913803342902408424961624,231611678173288654710444446758186810976853476049297778998259349349250592683609,28272909951365736212241750232075991779135941562933706812245443116115342939,51428221706615114286644031027101342555106375182041733093832337,170161387176995478250362725197010450066,421299990798264525456603355802465822738493447202101251382866360062,3451289533056739598935619370611201993579637728442029792285048177604351,3451258267465642554905456814805370309170033950660299104475722038556416,2971186667128732985179490137857,3451250036728464878993791010026359999837067106777722894791446864246530,3109849254287756101743765600003,421296175080628973944940206111312087016483756050625222670472361732,421299991999755995272226489201292297757022861897313999924050540542,421299991435833557751617264528797946646608288020066565035647743999]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 25843196991695834292564854304165176808858446147033823150036287767245890744745767172736380181391101985244175116190183222096363024367715812676646452222566941806301723011148811777564123477541978408335828639463171662727603983313098346659075899840190820140474488070988502561941381308557303693981771101947606548978265628924941669462524930100795773911880865518949196032044128484236445757118026382504981287134582794709657375346317050928593638962222912352834287765336127925588833736319483126402949779320975263646695443266486167834311513425554372197548058245139110264717569681605557819045741000783934553703026793436266326509879607768186951785086299644402034527920936026193951915342967752855471448510417593362960958724445636940427705857170895174488840576350130980364821196173470462894104512563221360095618801427721182100951295677284591508971746485257471204010226762293434863032342175680039951273931246774631241157709885309065148868150583708574200674089270581603537199123606488193729441565987110546917848716618061051460595647725355107160989416876761886503698290056940487216688440012226114692032414482097065003089949510809179722480873055574893375495704231486969362953109159750538894252086065740819073071726962959428388647874657549132262365197743625623890454688537180106751398239364880209790803103787735538609962118964484959441840578706353017632132010241212672450385215841952477016182611352567478292780226982908842594780530388244598237567263453980387288635508096441911464084232748170081977662914399893888626212316365920204602774482828990626718706321056991388416593465457864207273319266337773541109079197778973020551026994880714818640357735705083174907865784618158534066810933543328856593289616796669562522836492729522797624890789387828877657858643336351501827303721116982802699143799562678227141467700467983179527390544276656229692289597063281010677665853620809434497492308498298005758285755717785141764250139824960972382978942532220887557273541427006588134257089338315990974473413181300702493093640784821240931630226641644176427326094505029552156325533008249575387019191510121934966866424907316298563925809574690551058673295157093217446198997542371650962542386442308575988860079382552042643329992668916952634924807225040860592940428892586506922096347770022899776433016482266804148865983937195863953438272797434921903935947485099151109555834413161092610077366797146959829456406099191011199392409318790382780066391114423177564807430369630557496694683123095271089705029118689498901455051692396358491180601776858180200481031001973363686363198968217202354515708795011441929182317429562688498220249735893956696014900025428171312479510775293145513433002281062797489766199184492810749358514249120849980158899802768726496301604286367129487077837652683007988908124971902155536204721613239760667333064190050210851229820027728714429395177083508126409620)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [51428221610815141141794359045916562700636337226271886406498304,69998431895735264673169896413225428922221711937854102045278702196597871513579320653295284120714131462,3451282950235041280007872698311403109164246661792958981033143040915756,3109815400085126236027799714094,51428221532989448158367507197825630277789376038134913371486630,421299992073414559014245357078576414018422370305571402210834561448,455856189103761483319954125772950431564126304252924167895122065833,421299188261089490795652068664195735109339375567677119918058158507,1393966072005861599396469128630448390355373,3451269786801307067612421318208103143405582366172750235289900987365806,109983440222614745822390717655264874065014176004530,51428270737476877543889839543565445306256441403730331645688244,28272640312401330066054096230530034658832768696704082770929203674625259960,25560134924643046459298033950074412224387459300774899142009435428623464910498394880445,231612120100752524198517530940730849279694504671959763235268739339474122488267,28272909956299839182863918162682482799146139608953003914911829582492383694,2223439718739564014878395949709355520626599906886230593930141794804641606849640916,406213244093423620266146261,231611788816934462278700937041186902821728398097273727839138855002881450228183,421299188334685194986829187468239895721924259931938416895030376921,4817527259872215459177427962882503084426279390,421299188261089483122322452311851338005921181796401904965481576927,8544979008233289266583752639510703638338613964440457968771329014868315365524553424364538499611104,43204778195978277726919076989583014371,28272909954657347928665737272250846729043241392226580509453834084905040356,29420017049748986266983773214664235789175993624957018565611003105280240240117480940584327279225227380647947501387623051344383]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 9853634500776502299251689884673631562578719295510159088189343820331688797835143180645501372459729153711522262044290858849100362167886888770015521446883206017452490324243398521390843220967768359140997865111152008753761578881824148533897483810401092832966231697601312175761790020061603895212844633120359844369125527868214670774490930482456597337778700987497910905500669035173479261127839680211377313427968186173227563798762009325930621458091189626771620062095504986233504781215455594874376110183512591512798485251762029877714448268434273944537356572735092953353650689253744427334326318470276556265732928572545248060420847896249510765043342751115415006933822629220337492414985224628630416017210702136994981868612777881094860605280615152510643989230369127157975341133430933985590708509807935267494015332489484652611178980794264000366697486799218904914262457466866914223844464295418131874513560998400534467616960656558024770300128129300315092825160432061893455665689302989509988559892726293989842775601082599952742239663669679741437879990502429908846387886946223207359785694465467457448374500237782711995712537624174501134834043812610406057321539930942026446220747181661405957924507295888204523677943973753278091286643090081827913690638388478582057604776641251216033098329112983975445410538058765754295496306969753590503673201676262524582150886374158783171297050045430717424771909514618808545451243734834543594166759593871772672674649496619481546417839803415391588210576554724519180633924564644320200933099155111604074462516486763683338309004658477322033483354283217647380463216037455637269416964858505177076915237169782855688866367013218456350063217515419917141358908030140242171881887564199950794452608685894909804929457802186126626022329270617016768836710208736495624912242529618396337578883477711510287937358547092816697979109011146986526500756783604122519519457864873305094684786818783842766770519033896265567326294731293954640114204460761013619928331067214137093300962181607017432048913300320665526527898425535129989122693202684381177519204302643096156743408850375746526871479165642495331104950771690776695950074541130246264570062280616956012248896457044343111839599992839002819443840505890911495336714247671779526545500464486077059359741555400127714171932351552734059204292738776886052741115293163464106220948846761230913345232902255139582502631975801009055110245448021969155500846502810110396553333025001984337214385524399658055943875732831660215138944885282974867818433757116949999595109678424321691934405131774906755851490622650246937888035838667980830339709261577835225870399611224515619811536624024445046905746969813447554737821377301327824434066222793280458283877953626652722950353572933014418429546377339915626145432608072479876903928327375301254241579040939800903309907871547470562043646708472528114814689067262062584)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [4697656368543144713218377895463140419267007940827412905409486948382379569664845433871176304593889014684891655,2379064286674516981527675353561021836441092670599251346912358462078306404331731474,15543241089980931828921624344123297303307186303058911545393453833098717487395710614039,170161873994446093547750743328280328733,127330109599733246274186981833456207430815829740421009679227006595975652710275515046345249,3451289536070140720838634288613126034472247346522851994178186644470308,307104349952957440931084839,3451282952444581078890266787938846103020106327024660388198341847988780,231612230420841124351894212282661703361214901829745149326857973597119355730477,138255939232536870584416698647663917615,4090228851464844755786644896304,353934872533978293233682728428650461968945,1043086267697869835050626157478634114654758092080660192583248662880675750074354629414419872313,304684727570412294540835387,304671740107786097640880700,1897349297326551313095732073404443778024857533500184493631659948399459881668491838,5274020775876254605336801121712705,421294166408043714268612309410448489337429413353950914381515504194,231609027754350891974745143897334306845593512368448842963225800032499597752899,26861594019615181093444,231612340848789256023921732442389339550650531196056768767186227813000600795717,3451251684643919731014467233122585743801856172048838654557938290440774,304685909206868140266404424,421297581494720652073472169771984682500626358196826957577878157909,231610794790201124242658813844516002329186198649753679734123054599786871044698,28272802080309860632244918616107714547181214959921499697989620978636733021,309522645683349901532936798,1219687657563895478095173837044208116742752,11419337386788614214197956812252551509120072292,17526121473371511968435389931469414,3451282953449260635546347179667599715115976855331273150158806721673833,28558900526093807769041019041921644,3451282953649956188718958473747632402264532882640132123210337754200685,421299188261113437499979735508510502485323431864954182372774820469,28272734691963934294847304886917626038711906085926910897575383459211164284,3451266496595489828785727590196756347981922239277354254614802971146877,28272963882775191713437318804588101056186081636111873117766807547380939396,2379064286674516981527675230928459705182799777126614530317276280833704711779433105,28272963879483379080723932778042570822684264633004843795055123512270174914,71786506460147886157128891323620047580,127330231038771091405444628496721989952909497870124131272181849603850658345100526113176289,20771683422316459934362984196913954,380875690648601151396304874868309679990819980215652263339661908225919942212437,6277820162831658697935174242351930340272017019765408054106,24015403015424706445376279420255068,23042055352555132662802367977929565,231611678321588111854251618522326739959007563211309774678087566049403204451168,11329998273769535584764367175291858516746713955,23042055352555133149195526585760613,85080734083962072817891212690069273446,231612230528695719556784035863458545414727516511143899192489532290898445908848,3451282952444679167585079015405514018132385401437613001778039108844402,15543233679286889141118360140131962093874772502582178153437752921964768914098466241444,421299188530832643557544920904972489318192018688213866527417351079,1897367392822467035252734297126984923165328189804572970788474927615499183040936928,70000501373568444127817760553540032993507961278893787897148702022858249914541031558253948802727459823,231612230420846059860837549448538402908561547481535126777504972815939497016311,315254232048581692109174464596962221465531008559531585747552157343179280490756976613951173286079182407888512199080959]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 946542392688101996529958958726221289638983152936494854450798783371528930897227628415291443764851601028779593977728798323588782420205674093337544947919474657385145009387515582625547654249939523237884884954666216866291092272483402684301703005387315190495428683017117932674074498078849625555068605538204815857376458774843325281032839963227969597319443175697479843665987583846615927784099801801125217157404645822348014542375977209632649579065693019080649597605008543902539335704429968026870849235528712955298790882353814952780903025626863758344275763149834728738601929125667038499063479733417374239430147318066963910610176171202388744975822902633154260739814461674425191148176237370719277644348505885533751498306853479133782477394447251763938352318503119740328355871026993132558339108028512771970562329001222909325210964073696953564967693670279390445817112942948007488335391887852965180798332063731258691673920070555573212243393895247841814720787515584688070507013502921353417458915918563301931526355493311380187201161778843177289582548524579507023383353563106929972179439298568079706310946089586125502610402705086375400232317075570095614715937478559533116748560819086316430076507078491912559781087081944824925484057192891065263615140980084949921694561431786906207632389221627878329174473032137089633116547654785857146933377293276776812895411282054100513162117925911257875447243309098510492583042199839241395696950278487724696524301961221753439267076257914171687357242804266113394379231854586960869447169599645106420931098999971451445077368329451648691990442490183562332675984601024980816230529486355313662162637051263518201542793869459093553021637195008125488333731174550180689227284314820325461607452337574838028149619034322241597991667272039844407096452283857951780810651816850829163707613048703184461940996527699875547809054624484729320464954701237241357363974591748001545258804005220665497592617300752889496960818967525130100889238455402452849111057462680696946213304677214843404473540021650602835172188153564324727826016246031592893820225892228476536998238884173941412480220864746594375296154881013696572602387168192868825311524409126395845606109730010246043059381038985020140678483919351861572776325407899632573664016831898115354818816016965108294596419914696435505228748519911519301815104010580387941743672830557967411374350483176954695683282055557332926960803404224826172824851879730797913240372175901889961828548192523626125259880200581141662020114884889449072316769136357627732146320782895759161353605449886652260770087507536498348182067098768924392296668280785294002375302036965357154363281711448078703450050845034180402824152238792005346959356730295940830575964336431380845803995712894899396381308963882122604458181116604487455144207828094702863524669217787157605374344633103748002145052115591159103716282928081353777010781851337439103618233766532301694901153849357762733875311035228594032293243986362077165986160828551812562890744672360445173634366888358232711614254624194803275782655501320637384830881626562458000236851362170489645951291178496362716618236)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [17243083729801643874424087661706934189014355035259000561938039647219667543023702916202,1267794471994133433363144293486,3451269787002051708535749065273725211877396192770469365088153559284852,51428246232511077006641524780315301908642417863993752013421685,140912934652882389667612260199467596919,421295169984134742371925539876821702935072541735054617238305684603,3451189146832566646233760454471230729966989710406920739424803805379722,3451282950034223073311907306663860118440358837372223208473339372682380,3070162632316232565382242417805,127329866699411903504488217315733011935853789184578924330149387433275506732343324618701973,127330231009123793542593346490110194908953140341298070410245474566307271810679608265587873,1897368297227308313751699649471625270042921161231116403491872921294097706904370343,1897368297116772514312617578306057742827691022079819264799352415189904186504297641,3451289536070140762742809278766264902269545153235555279049807528639658,127330170300723625365516562023177890786143283439943712845661414918460483942781782806412461,231612340956642207934456212464648859238487305005117668986559302744791122361521,127329866721650318343621149050621416980053280337979384107639623248603484822903595331402945,25962742190879372964783418978614466,28272990839433260279028886086371238945164124570547278391670429907738868938,28272909946426008369914552414481086793089917568149081230493875795712195795,1372139477290902881174489321208352678591702,16876945707096785960011804034153687,2535602258555027240652827573465,66506085849382145958962746101355946124067038215440,28272977359459926703708988752863689990830917016959651707408484846151843092,1393966072005891309957411977757045969337704,3451282952444581016023407991982748589746160254185875309195587610393975,3451282953047575200256771558269846776909313463429969692429216564297084,1043088257780247050571170434650042541768173020822071821098244541743699793358029542821037260212,1897366487865378182892568691376460796196481154397247015475090599290194052074356161,1043086268183759406966539638694264519180280182727503875180758263601101974319665902236818390473,52380568907642425956387772771366626158655931848649465851590302478249217740761904050367112518062315367252558204488495847120214962672879305101320580414975]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 8059620854854754149514540269472143695359726143023555548008706901020344536099414148442074836110882207479516303833035528741177400718741047929359790630043574332326671688614434668654355239923216192365668938785652907820714879571224065793588790657360925661317431551787110675105250143443614698479130576724631969357766234473258719497116999414853716002237103163505865087149814249923040292665738550553312162535557586180537852675859713877388671312777063252957419441877622619587441194058792697156527834528012021400892468236285827592115280598893879666868910524689419822125337438989757368454746217880140477192447620731470798598816140320507100812253735855786499673867553218066762771176226801469148730818161829507335886135718248898903845652469870963227701443962523027706996784528893226770900511883496913892885667520602045870936781870662998722050955451291862754603942681764044034312591274635021908327534567518799971096361050064650649720106452493230303808221592927532876965858510502877130280614861626240465845838441749542151802952059001739644525333027453055853242639996252566953219076515564286314497311355957783134775501561646079676291730928704095772188104299317208551623579956108315027990891219316138409825056092610086723676753375641400776227163857805269449181715272374325336728360034327425309080712725023443173247561535976348843246231880386187835587680118574044580522084610470321002165101387038414073934895252048521174654759940959186754282641653198601914472668993436019093069817681094040181660273774623912839196410814273035258902191259614553892271032996910310151067117625341867276071187513556041146687418941364221062893411369529323961322733025766372861778827436737956075136474934902127325131982036877441143255359311017700354322564118940394490499131965219519724435616080545813460357854424362843775799622841023155023641221137128432519935281705176588332357753746141242302631983048757030258738360086747154676990421735961109917167348295484992386330385464133312125730078305861426225461139269226445620658735577353929932497173249114002930476548729324506118756282726922505041874322552918583034483429721957598964371718981146185844812158766768461102437198914158994651238360405410095273313424520138588947670425959183191814659809952985392353594737845322068029165373474212845042668365944040073434672151355916566795835765321190558676136562088323481915295203159638970258263965076105929575293047037924692266059833848028974725318024506512357707668743715485072763744543451657727803669182638450133522122178646539926773278238904845529994338215629151833563493646122605502124826472971711433224580966138043651533120267207418044343952562734956732373327581076761082119896711528089359207164563771582994318512681959902418499325724785031490953441202499379525119178290584812547435958614497458669173018088969394427633354138808207045178716682781582326349288980319776840221303447772525512877145295498621915038994601829373877176650626021979976046113731565909)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [421299188530832643557544920896332263956674821694294033268579679881,421299188530832643557544920896329911197160798100524855387430502076,1897311298298370013864645405682337495858678124266538061982848197165541195879595734,11329932899673622412510590315628962287125806976,3451282952444654674587150010850643156422515286868045076289719905468351,25151356629110853625134670737817536,3451282952444654674587150010850630525835690276835126288230259197132744,4090221597762209006830914060233,3451282952444654674587150010850630525835343646370128544049359760572405,421299188530832643557634129338259850520483072212721021243414724598,15543233679287220640688406436840559509597454347270986591896354005642938765400431575032,1897362868478950235679102629903936371602679853796492591850790548008083727368241149,1361277029841975555579562846879572659421183]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 4102238707289833320437551123689518701668019795237004310939312587416627597298973956448275207384219417237245141691163761462121025200203522198072422217573290956219960400040621293516262982361572262638399247942286202441234066123525429854405018028675363309285053911262813543945104311730456988286281927450339363911103344703950051381931084516578587134175224356922795692605421951843433652051853554972938886554798380204725898562656246907794074705466675458594152288682569804206318017723910940407663450357952496712658385445622608079765050523751255345424964688805682990473829668857082501432645486893152234716505677472208841391575945657545269665744074395464617910421276229706947664011027859857059547860603552035808333496074121097343380345938069540161879584647807673260683154047536247875625761480111994570739438367646898205571015381428498021761855187181221014827134431315655820687003947752030000479491181206679842254254719654851900696672614918921142172516834437429500960805981718845076126160175679520472064011792103378477127542058069621098172833915528088494986410111993048406433173010146369981969907635560268103302767068848126873527663553769458658228902821425885533935418681848815579463079928363146566049357159422166962255370640323490596947998158323495118373162435398462683561242891913233312235274821502957111802276342208505360936322074483009388404212282578161886269069979143540670128310505462862885181174809935943822328978917794836372258751414749033425034981915101193035983217144421223618817941218628834031716563502884040618395476462148154263492486555829829050891357489958639447370957667211827718727544956880545546739324164641472296187945797981951266821196617122279896473138091683560848385669305384345726393171333594213758017810855032701769926307030675124987897905810869825490920434697061310148127439256931458857570757842719825856421747463803784396907210844933499578062273678130533007908644540534290577230413556613180216414452274488426323553665998521427233958735989899980546993763659273005292605545235433380804925728375671235826009474136782310331190407518140309104405857111618793933286844804756868772144526024470039705954471477427461896601681334704732478255482034912281696981746705877809679712679281405282625764263445130346301476395549737079695318750668859218693596153526126260671045247133392275792961804849854745256986715563389465458734159531574417910362858820913376408015149238499933687091868526418318635596567201922766147605083058180508263429888945623834517664233574362961935639310005033284078373362610968151797687766222968644059967766489568269655406553342655075731530729987231696723801459180436426973181899757233110401948783819056539361108837454751057979198716417403317009534278604000887319378361090178397460313803166267121479709935667081101727901718726667627399178407592293688861288117274435907118428669248575665822144611748596)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [3763492480381408793662777606313,51426725787409643027836468353380077153518718574850697323102378,1219692976910243187529131847709437320806571,7870416796778450672546703618130095,36454045187287943954608,28272572899366407273316492545679088127593968364766355913367530902618292411,760351717444267070356418491428258967890043235992387774,368629581819388087014023900585131633626127909279970008839526072518,189993019082694157550509599613155251523233031414889003982110371715191781723754228117061831,11240566564731913744013162069471795005872554184,25476509113255237986127862142255306,6752763275322246256439636425815337953587199019473093319216356739275709285338070417526048345003341155559981266,3070196483124643542324197966035,824311925059609945862073509918924292666814645563731707584276957797015519124994892450007236055939064709336,15543011306905372913801332627532831187848303870037119578359510586434064273970706694375,28558900489821015503961362915049705,28272950358365802070128090390865017418487564690485889472762565795003678956,421291755240772731988184466414185688949989859950113104474533544173,9991724807691413392936790795590010089167962350,1238076657496366618994812567796,1499385804988064928238258160743984891869858129241488825815039600165577838588330261203095011573,421287737650459797876467368619130843691450409850346677251014050038,421294366932002286556318125747049262279865049585272848704395460857,421291152957795139286959025990724236204356403230503902349280329978,232139881090491981160169723,3451291179565755710632140469149848153278185758183468377579611248050428,3451266495993059614879639222398383485307384390569107002767415496851709,281713662087026933195391230,3451241808402380914283558701789379205421454890313558950944428946014463,3451264850086228344178464705676457302459491975680570528966462701224192,3451264850890285844595652344769047953888498995668181621680777622110465,3451264850889697366307959843447438348630073276941672025857859118874882,421287737650459803357098465034597256183856961156752351212384207107,421287737650459803357945953241837997948404888005043896940816679172,421300393685227202712087034672846278601199031953163833965041074437,421300393685355912046075670792196549067895004412221973321097330950,421299188334691173258830669161520054003363819342080659097452986631,51428221532989448158367485929528660611818556177720823142859017,421294366931990313934905110990343337693715437794775827305003401483,51428123552052613197683248347075316315377988155457203854033164,421294366931963371882926996849843128267181235388090771754701472013,28272990818040495854839941949504177611493511358620399123278487691323162894,3451292823463252468754771414050936994968203323082838298977374659592463,37487819466748268167440,25679903520584933622033,299847252287594820502077714,20203696699860567391509100359106835,28272761658491815568138857390964851923785982244405538632406593071316123924,16677027686300771467541,3451241810813106766682942399268063468445164895033584757654181020352790,3451292821052600122260899121943563994359993272304857739989877542273303,231611678240693458695265842631325942043889877329997881784745443928769624457496,28272586390863093809219897974672369058116726540347242270406210099121930521,28272761658491815568138857391812340147642723458844939514607995053556023578,3451292827078053814907297241857600086527629030968809149401637868978459,3451282944409081613137636598926216825548224936944879276089803264672028,3451289536069454105964547558524910391766885238002327761248456778105117,421296777559709118253028305379967612470838067099770023284585709854,421299991901754106349793029118206179417298629876061534765596983583,20771693319790375024679627055874336,304685907207250112625557793,127330109599733245500894828284949558343777611844434279206772538183900935950213841182179618,304676167326363787934253347,3451289536069405066107239850081442924662016428108451961596546902835492,3451266495993133174665600785063584685964687605409920702245280309756197,127330231038771091184453939082864125189928644177705893606163690139025701776857103151841574,28272586389217187517387627185528350077135699701548576737184342407786709287,3451282950033953333136954107832612466921093907096966905086802832310568,20771683422307752566704254169956650,231612341010570324973962729433090162081993224334965418198444098821745101685035,28272963881132700164955077006576664078557758643369633971959567537004265772,231612340781371282779063226210067423011330764455448065995640957237655893885229,28272990799935927545488521859044046702659391482084680297420682984262910254,17971584564386292276018885876937471109294572969228763719135382817029079859727593718065,421295974360472057021857385586400982449403137074881448744615592243,421299188653333509046359826889578503811111502190980908707021242679,3451292826476506510006382782670520783075666864490190783345710146175288,379621155274132930663104825,305894244352561382026789178,309522350535468912777806139,231612341010530832262524710280274001882762230751882281637524968791178134602050,3451282950034173949635653374226081559629876192336610088417369311330629,28272990846016885544437684591478997395378500071687065391365956293421351239,231612120033334557181451276365851171047707675677473035582124248330842145734985,6204290328156666270941730472781842536571299206165399748940,379620269830417386161750350,51426725787409643027689463711846728846635117396427010068103567,10142323978210235342801102615527825,2773092081736095763897082102163,83085918029498247928316704618814685595,1165323844512294937265601594367298232265160359057897987685662629089684454756829441594615218593,2040878517507866404662473923923768543245248042680162039643115711829816867517336746513580687975750614479833227089326982014385264968112,386676681730819221739007268599526018753991791633163871180275714669979349529939095463340302276312968414943434896490935,47356518900102898932558965171283479584637131490520025546620885053190216680151131224599233811676539728802573384927883495486879043250436658068149950007599359370379775]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 168046455794443346125702953701274056058827754886986997923352107183819671187433318829688859663368145115228614814307109399578611163971218796083505603669608598165931228777019146962639874551226703468959370212018337338414547563002272389639211895503131723566408943796446511873336649925669080362964189942564001106246490387439704951757094118151801250669556832157887094626428229053770400519501652224850735943258400173766332558688742066314722380699206255556749852295528523176809631452950403236677501041860484276837019841196437890427986222093812579625115380378563351868305915499850382706838410182405003499610599685705992624119512444273229752486552447599317810096292032901806431379812252576246368285465412268522627225057875597094872499516342371948785524349171109626290028938938315180687413022994761084644832563826079591519224622537718585367761236545103641624861877825779135912840420053522843218062269626618871976106437822025424602833307772972158692418995518674283854461744852424252743585421395921095170677404900262357988218906727623585472883410648776703087712171444434877053181324959252284037882728222092015657999705986118400143600562624615717004740304887598418705834503251206748910472411021814628331716857378455001651023695537288343183873278024968147338328116856373659553375000348098135839711596005375139877084886713227234449114870006233142641448684869694419685939626859848384716342303240734596108703265994626278063549342270226493423403022492399823133207157209157290869619992907089004303359034558103534038643428026365078709677164117499402115638566815472995609644607850278675214427991364549565782160194853000842024214552276554686900845886344299008210967904772592749967737449493834114390754914005221692834891435005705878063766710797331654112572208708766024800894477278721121288412172857569325003725774582955491124807038218938779972828214100674104857295481327750449320702709707937524221121022992870546098140335087856618131474818386672298007258652594174193138040912023534451130445746271300426859818086295501529428684651089520359365707669168027700713056417828799142870559367746335686638454627297994191197325710023767673379594816411831398140569509959819805162457454496463980293199902570279220689409627490875429540282500048658065426354790280380319102438677757791613686685436779756279427686103989139390533131364085791011631402532134705205354796474123804087111320952132175685861496739359758399229009451725504284388292218869917681447665773915671707301669966155821460834410989551648967349321101732970383223579566239447733342351738290754920762347070160270739152775585454047444897180293701150634282178014755441659050567423553710677034197129520683938676552010107891531545978955027818972038357279039172511945986728257087342030527511900635265764181328187340103063459653264496978199873860559113688693166331351960857636671392552956081838546129459751502168152864086988398345328096588005915919141936458733173727751288416044423465924510378189170530669102479557327300255561455435139704358971859407150291659473377255346193513920634004970254334082954078355962033368830477983968551127399916562746027223151890341797765370087020725151908535921813799335120104587775978541715270241909112779523486230842763517318389234201243697885)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [421300392532760624060915357453132032962953634874987177697998586521,2931567749578026538715784069787,26043881732821378235887833511903937,231605383093062745833037542547689843799873069718350020321231585614403403170526,51427608534773101802824145249823175795758705705447680249873119,159656302084162804575448410524362619085876430954796960130428655496892778397022236468626179,1279412781312928860421944336836900876538224394250510717408747322759038047422476930605105595150,24340010744287881575528233089516403,886076301097042549555025457428631789987652491685315446,51428221703615014927187068572661642601372937621461971044844407,25317301313114830325433101614240773812287320756039004385978832965166152995700359480192,107183830244823606665428533187611085022615956305622643550655453872941969052265915104675707079277593487,195466246327222064875475107340315978662140590468726232290675997365823977741475201614955409,51428123552052613197683248347074850842669219014769914101547947,353934872452848664491367885220452628120494,2379064293300328275830479341536649865993782197572849112230482141934813406181508028,17425208938447805974822787215250926802822380662244064896767470962841803216201584296893,51428123552052613197683248347399914097198929146577953418560469,421299188138415007315421170480509288225242449789654102420023591928,57424142002797132048563575905537475984485768583192696772366335495251560838121327654297884998287743259109120459775]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 23346354780824955430735085325997949699591426011904559377601167239097664997106751286537723216742765142010724102438530940326799095808941026939043097174424567420350301930014762826249339237999650955823168587669143670664906235720290954276036705844736009976224104053840929833990438104422332755933849105731609659333699566367846747579647385136325555885450480796611913750028062516650157504566013466123058752935184215324497679533384282406834024327842367217753563484531749718534372547862534481221501415324923875088008120861002538977492000893860797354367716692134432865682700428544399703982657511051318689525040369101257560969695551394382892910735116842415050179508863313329348632576826534813131481772602231060874008325437840308486532194512648572810445759223479803638568370695498107667280961896575493347481680038526748740327120368856654946812840372833163826666076647278895968224689265621657386520812975513452010405491235578203886623261400705520959871029140484479964985314428321118270035691493329720662261369881806544185691677515848937125775699622991257903573196053809534218847058899560418724262148651038668611858363178927109145661353156371722117644965283786331067792670946514594292439852873637262209829003835119543992063114640472818826851516665031879327580907389265701192947529624419993126217521938849147193529095910451752230681605874875869689342557792938807776374888145972900217586913261156887356516422144911936236324200372017811134837747064797562382357581889904885243320744228398701359607731324695287579569380465364150736023958280912564332556955755409587331543895611241021955034963968880029053251869776522189665756803989405555678878026597385566600846138798292349036123604854791191221098185990056914108089318471451579982796118539837786181745788712510153804598579070811907362561181051911050987125467822299051301000058398619590551367337633547866402468376217999413751348280063754206925547362599488200446361429876592924444322769124993920706790815689163020218425909086309718629879123100449908168006564899710924805514398811544434524427947884491360788287914241309997157312388021408277571656035445474684415149862894791360829087862246502747084114392165629934510816919386602570982911368836792401578245319234307365016172957655823167442250669999005820728328100884862646736995582344035269100231101788372866100295572326494825573076743496964446188092367086059548846041241893228895056760179732105639304347144012669122428811321127545627255371946234022932077568861782976240939563107597383352425196670033010196457478906069434492157561263700780355440286463802285181991632408173958829579326883956931452754992470277009734859117234681860243031170521955055338524967250480967126726458782338882394027237958569685061044621838770874911579789216234084079429521946839984567128758084548090008238472316936820901719235795461259538440227371777019067866005340240265775432344)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [3451287879114703068688892143348509941981001228690364274447053920977947,6277847113287672509482818401742535503255519890465128105016,3060848108103834740181661190638657634689876012642020315466926218710165387205067835,421299187329233416495405823754554823180945143963396264341604844676,28272990846016885544515509553934482379288677837969743726770809568217711749,51428123453274832741480572928230356023168330103501498321126537,51428123564025234610698005055677259760834313412777233959797899,1434212593388447100653036425250502998442890297030656488814684603116731956967666416163546612878,170161873994446093842952680705628062863,51426725787409643295467208083389738009784028172991391878530192,92084594876699109753303612442379658570369451443355,421299187329227429819011696594745966673452159672697279142670812358,2079954714274128687559286910703878406128994,421299187329248382272172190203752744147490530277043234229703329247,2270512840398891331988923005068078958429679,3451282942601031105077343818482380887505980031586448947571492601644540,499295071210820334376633853,1897368297558605626599105699382172013781581770312211782155210777203772053353580031]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 372270791350389373603919327088718727656347763744597862743860157613347107013597473476338398165100471907404068349794584240587899122973552629638567148116878604951729708441045134340054162273461337177721087777313838684326399599271109435304798868686628444024661341936846494577388994380308819131851928622053337435838865875838566902449434429916730551136501162963291181099276448200590914289799587852856061530461674190830370226161435466885339087360009762628746571778975045372611518486526542729500556054126824897838377319476716741725381290001949672721497684488930643194563967800589607107276217636707895239064262135328729878905011780226045959707629767730504169070866759946255866235559766669705708687442692949267662476501517688988148413348016887177500493447627002516778108840326082144543976356276144434890309181698298859137541562763137735736008025054923570300331185686478308372570646820315214249111075477357850949005859809199912881197197354601743743814692106667428783463908889126324873329189644359558245020120431321887158418919221313036746008313355606575353435973708691809274445477247342821442797260058227612129980734344673714870096161125650411861808482261692932979789475843493582327360398889123405854642704303874211335033540834912221938065696652471584386053727799706470735978438723441105594020110269207736212957658491437966268646963288506240481252582125741628770920165327802141076123487372422946014778917021053043116793034577976455652533266156936788297484565799714457159619186604194346413285329572479812166053985334801042021610681471470000271195415823029157511677855576731791035600003953153103289101193430786325563486342955189205814077714705721247738924080835616125628885674342553503354413364313013169606359797086729472870966539093261585181817092320975717550792243747900301638118413618631426050286446417916549244699584081049202350371909115993518493589819595315705876947678484403311871073064114539378012360519440795927799284008964960620684016073777743474405338664559569009550246056441693840457048740697757038813340794767864712248689988084588162720707149619095001810154351113867995081121417238592564064697164164778705962342106731406280118256949059173187550142210724756562197720224107173631662465632401167245229694057990821975107993980591150671833806105716188084345384199150093778215688425854608761966473803416469723675500511355863831466397290952052547096325483090695941166518647161726699093929884942185589943941445592418141070430681569958872759603169645244200824197504159271662447341118234703570056066695728367914422618493441045622036443606373967085330308793459086183733627365425335572201999094745559774070749259775659737412460807618379134600489835635841760208344370701832404861932541845700495197647159584569297656349319788664258314415738564279600495966983327782523546086950249161931899052389806290698449467736525191723650492601590161378655775054169275017399947772)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [104453505313258143505879204415576109519107468875975649562047685538476252745572186680442018550692890611,6277847101229837981137762572680670487114918360113233184756,231612340970125468459564806122963174543916106272994753357036339360499640485879,231612340916169371815462649144590106177662706245512265854882139189958602049529,231612341010571975901935953006379850248095325620579121187118665621946973997055]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 30121391114745399405535141332647250895045730942242435548183190325100878194824645525180492112185731122158462655249753909451535529857633677749320573829245234209766610356634240804525256878345856574001155514729975657038503981095935469015218509756828361325418464912762771428327987302758096075038537694171353381646039995944537339763499753502169744614739039963640387452349587700349737260181495920405737694572762335518311995554198992484197330348852915892288541886554799511462910288495994107791382486835547461230465707108660852478886365202840167423156266392723908954338609227403733853281642660018342807150774312303961866789741437454962588320154798725202635402659022756583150340253194843284749030961810637067602912444228113391297600102864230709061028163903113068666180061175504578010928108494862877882789089452615224202373169327378360099875604799182338418854274575981157186840921398223939515629015796380078139061023278166210056208596505643697799923941756600322068440197472516926456833126796393364913711557947185908084527844602552754497010042193459659314818914970397141599342584057620748994978207125454302982068429874148526566291123558465667303215197161233366090356268764509578890399725993879600565557226263920447014110841276364262403501808526692299467528350605170685434414774799014556260147373145232857494557719219776143952181793535753518539781470057790747556695691772087247363504959979331530422008915289243377443451247643006796864678885531393631667907671625112899203144379530926855822548161688891869602029324576690008631504956423545830942356278593462629245649752745416141055671258675992074191858279174185774318764952489386683756201868489739246389265605037320187584711008728085879317329559241421950913694150264371592465539727438629255771498062989697380775127731751550673430751216052243001953661036355464544409755108982669791603498846623068647062265772195513929301205684673260158590786860035524205582170556583288435941494683877339999458897723008226103047983538833702315576859147202843460947630755572854560738515995677298517631851433695584470202053639195791505253501193342051905998931906784406593094177828611649031009720986640599955889050247352214697702284560488384894707546084718974801402487043660670858095905020246029927024029899925736883031615422014698982021185739975090483866984147049107322029156663868760992207014892993523421322348111862918867522801795568338695774024137475511563976247494606355615996846181730198601956014910997654240587765718384379532293531981293380742056363027397430962329119593162954826718981131590511007272275987806847997449305997749809450638764422534773897282217771095421038715399002302621539554358420684828388498711885742977598023459682072663670383301691565160692813312731538040682963608273469319483662144673904503061605409792433859792288722063037944514070054633266480826829057)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [766338757474345456681855782739904084232351385624955074,680607938620102616975525466379855418280136,6277862067006604249583645465260512631693111106990855080137,231612340633080054966313934694358097355300848430999567800571644514060032985328,5274040586543808204226472801388796,6277856080695897742205292340708160996584499204713148762365,766317930629993126208517023389662562671103195774634238,231612340943076656511358790874559066142394568188108569999175785588235811965188,6277676487720903793369941565687074644305696916370359241148,51427534974987140240158944049165525950452894243774517490928062,51426725787409643027711241783329272760230204193896349322627563,15543241080029165520858048586546377801890068187087193915083151190308011831137600981486,51426725787409643875286563969026696593537669162587637618231794,11330150744191395650417249884318726496428411379,573444380892289844124061770006804838607974749321814619782484126332793351594783261280325126290067468241407]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 3698788835090336615641172707354879940281345215780387850170121420083340664202521770102897387833315291286487677807004879365250987647191228109010236786023729687408528265419006269116125170551439410814091685322096601324989170317417978701714938988357345110603671808424375941086707545786029648291628116947035455531146308346883272728384234592638025237266153218499155712124648931187952241284086445948330108041196764180394942612957586128281614746254597391804351170077108520091817688791232507211205806354197471433834822902212962112287776426082813375560977123380311680350993460813560660574139112903114302544267709997537773346154965776038523602985952793728959958587502467537068921603737335562514590402147871956346624394956059921884876493186465323384869685241702733416301084145677882715265598283021320724372129769129666723749885588797473294188603056012792646465497620966136157374042958475316935812988979051550768785758322107180014508440894540499563395810937882897776623632933930558363416106811427147420952852021824772283596399481593375797618774668327884781973926323612275014029389508416118853420707987512251139429945361177357228990904749897126254036480844422311565266682335365972264551036641922614690762977136261700282277105414632590162454301099686718336952662690287763807635542900440634698871087847619651928532374780127643524735006413033860475886722913678099138732373606074553046356399811520485702424251859796867159866582542160957064798973839739000011382013878171766792170977063783362406099813148171865741225827707528127497212825365106041086571838469294083199079409918623884035113349562110616408843966864606858601109061527697562208120416286725983028679330166816914032682913691196116283138139793206379229953109006862485080097300434222730598930951953333819772228548152157239791137529103688962714092424556299514989506454581802957179669497675023652495388739773413289742594434313482709433962508876098760221920547207975666091462834567880124996526460020127588158404946697906348448955756944417966043356075139144584537812017286088645778974426503468982638283689816370757467872948655826868268859898976378038503216295419788980701411808716292077159623463667660597480282783052684600733608031866643678398326010829002873038742806907028743099249035066755557428252356813274396979834882987983703314772182315749340077770746354222117082260898087576986495816681008796229616991343385919052730838043457886575802057887798834629850891256968168967244435942131430890897349712615624150874567680792251254226264065740609862001347821642772359687099540425032232697585029170760622452484937856600705892633532260268134453242428585385288104361236320420974564241609398433638852769913059025202144331251472017058136701894572366087181346481619059469607118357011354351236312506977502536392099810141248043117713982895362674141839861315364902859111709769071307724799960226430739355935424363137863202317421532507858654852308601660261208251663638781820473892)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [93544669266356582789125613206745918266222415104681]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 170 s29 18944 (Replay.Compact.unpack 170 18944 31775408991818424959706249588138352983899498880792645721171820323200475624015799682247719572583171521815812263450538747899601071586726780576022659809177055332053109045183196569124829408088346859684181011210112833950243041033098615768224901846896968538944263409349837744301607160000493977257662912619771989685024089385106704568511274200415285239517568596570412788863063623374646086812635610438192156588062582579053866392302918476970064936476464402202144143674582652481355447740672821071203517679973564240176274061246388140137602046484739112627395752580285364471474463485595655136172461307737058472922595825385058783443118778944317274099539104595693300702706407568043627784545875562319075499737907649600092861663804517685978949391009181937129067882981351832294075906010950633631735424193937868406528668009969299162076936511316972670939790447303912523353879299016585330305099429730454444660722489389761228132793019635270981095206035045518921217672252)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195429857281717411127802590434831394647528616865391594509959168 := by
  have h := step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))) 19113
  rw [show get s30 19113 = 115792089237316195429857281717411127802590434831394647528616865391594509959168 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have bit2 : assign z 90 = true := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 20 = true := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 60 = false := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 29 = true := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 28 = false := by
    have eq : assign z 28 = true ↔ Seen z 27 0 := cell (x:=27) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 15 = true := by
    have eq : assign z 15 = true ↔ Seen z 14 0 := cell (x:=14) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (115792089237316195429857281717411127802590434831394647528616865391594509959168 : Nat).testBit i → i=29 ∨ i=31 ∨ i=41 ∨ i=56 ∨ i=59 ∨ i=65 ∨ i=120 ∨ i=156 ∨ i=181 ∨ i=182 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195429857281717411127802590434831394647528616865391594509959168 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195429857281717411127802590434831394647528616865391594509959168 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195429857281717411127802590434831394647528616865391594509959168 : Nat).testBit i.val → i.val=29 ∨ i.val=31 ∨ i.val=41 ∨ i.val=56 ∨ i.val=59 ∨ i.val=65 ∨ i.val=120 ∨ i.val=156 ∨ i.val=181 ∨ i.val=182 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
