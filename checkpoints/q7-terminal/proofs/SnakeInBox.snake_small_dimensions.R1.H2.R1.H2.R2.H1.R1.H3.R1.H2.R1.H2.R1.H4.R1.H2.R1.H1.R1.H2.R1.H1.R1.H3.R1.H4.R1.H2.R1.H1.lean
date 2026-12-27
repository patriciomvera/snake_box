import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (leaf 10939883651))) (.fork (.fork (leaf 10939949187) (leaf 58638879653990817760051331)) (.fork (leaf 1089541) (leaf 11545744547843))))) (.fork (.fork (.fork (leaf 20341837570051) (.fork (leaf 20342374440963) (leaf 77524764762243))) (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (leaf 90719172731011)))) (.fork (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (.fork (leaf 7231862348606289805445) (leaf 1105927)) (.fork (leaf 39033266823171) (leaf 39033669476355))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 39035280089091) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 79791760605869319544422404) (leaf 84122371432581)))) (.fork (.fork (.fork (leaf 92918464454789) (leaf 92919001325701)) (.fork (leaf 92919001391241) (leaf 110511187435657))) (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 7379382255801213173892) (leaf 41232558546947))))) (.fork (.fork (.fork (leaf 41232692764675) (.fork (leaf 111609893707907) (leaf 111610027925635))) (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (leaf 42334217707533)))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 81000833945388945089052676)) (.fork (leaf 86321394720901) (leaf 95117487743109))) (.fork (.fork (leaf 112709673787525) (leaf 112710479126669)) (.fork (leaf 112711552868493) (leaf 7527046280383705464964))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 81605370723237347941498886) (.fork (leaf 96217938927759) (leaf 7600770206283894702214))) (.fork (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)) (.fork (leaf 1187857) (leaf 82209907429036952849055752)))) (.fork (.fork (.fork (leaf 114910844559503) (leaf 6493974569610265067656)) (.fork (leaf 7674566190327676371080) (leaf 7674638256168252850316))) (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 1204243) (leaf 12645793161219))))) (.fork (.fork (.fork (leaf 14844816416771) (.fork (leaf 83023128322179) (leaf 85222151577731))) (.fork (.fork (leaf 116008477155459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (leaf 7748434236364146507923)))) (.fork (.fork (.fork (leaf 1220629) (leaf 29138736029715)) (.fork (leaf 29139004465171) (leaf 46732801122323))) (.fork (.fork (leaf 29138736029701) (leaf 46732801155093)) (.fork (leaf 29139004465157) (leaf 46732801122309))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 83418980732527781374738436) (.fork (leaf 86321931657363) (leaf 117108257235091))) (.fork (.fork (leaf 117108525670547) (leaf 86321931657349)) (.fork (leaf 117108525703317) (leaf 117108257235077)))) (.fork (.fork (.fork (leaf 117108525670533) (leaf 1237015)) (.fork (leaf 87421443301523) (leaf 118208171548823))) (.fork (.fork (leaf 7896026205551422750854) (leaf 1253401)) (.fork (leaf 84628054252200188107210760) (leaf 84122774184073))))) (.fork (.fork (.fork (leaf 101715094462613) (.fork (leaf 119307280507029) (leaf 119307280507017))) (.fork (.fork (leaf 119309428007061) (leaf 6789122479188201341064)) (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596)))) (.fork (.fork (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (leaf 1269787))) (.fork (.fork (leaf 32437673631771) (leaf 32437673615379)) (.fork (leaf 50031738740763) (leaf 85231410240267290920763402))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 85232590831888008332066826) (.fork (leaf 85232590957988797898440714) (leaf 87421711769747))) (.fork (.fork (leaf 102815008792731) (leaf 120407194837147)) (.fork (leaf 102814874558611) (leaf 120407060603027)))) (.fork (.fork (.fork (leaf 102815008776339) (leaf 120407194820755)) (.fork (leaf 120409073901723) (leaf 1286173))) (.fork (.fork (leaf 15944730714125) (leaf 85835946946058649289785356)) (.fork (leaf 85837127663781805736280076) (leaf 103914654638235))))) (.fork (.fork (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 121508719730837))) (.fork (.fork (leaf 6936696433977169445004) (leaf 8117288054694580748428)) (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724)))) (.fork (.fork (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572)) (.fork (leaf 1302559) (leaf 34636831121435))) (.fork (.fork (leaf 52228882915351) (leaf 86440483642843358226989070)) (.fork (leaf 86441664369572614550798358) (leaf 87421577519247))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122606218043535))) (.fork (.fork (leaf 122608365592727) (leaf 7010483411371519295630)) (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)))) (.fork (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 1318945) (leaf 35736342749213))) (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 53330676293663) (leaf 35736342732825))))) (.fork (.fork (.fork (leaf 35736342700049) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (.fork (leaf 87046200935750735069642768) (leaf 88521357631641)) (.fork (leaf 88521357631633) (leaf 123705863954589)))) (.fork (.fork (.fork (leaf 88521357598865) (leaf 123705863954585)) (.fork (leaf 123705863954577) (leaf 88521223381137))) (.fork (.fork (leaf 123705863938201) (leaf 1335331)) (.fork (leaf 91820295217283) (leaf 94019318472835))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 98417364983939) (.fork (leaf 124805644050563) (leaf 94019452690563))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 8338730055520019054755) (leaf 1351717)))) (.fork (.fork (.fork (leaf 29140078338083) (leaf 55528357404707)) (.fork (leaf 55528894275619) (leaf 29140078338053))) (.fork (.fork (leaf 55528894341157) (leaf 55528894275589)) (.fork (leaf 125905424130211) (leaf 125905424130181))))) (.fork (.fork (.fork (leaf 8412526040113556504708) (.fork (leaf 88859811120682653817520134) (leaf 96218610196643))) (.fork (.fork (leaf 127004935774371) (leaf 127005338443943)) (.fork (leaf 8486322024707295297670) (leaf 97318121824421)))) (.fork (.fork (.fork (leaf 97318121824393) (leaf 128105521160359)) (.fork (leaf 128104447402121) (leaf 101716705222821))) (.fork (.fork (leaf 97318121808009) (leaf 128104984289445)) (.fork (leaf 101716168319113) (leaf 128105521160357))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 128104447385737) (.fork (leaf 128105521225897) (leaf 128104984289417))) (.fork (.fork (leaf 128105521160329) (leaf 6789194545579406164104)) (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240)))) (.fork (.fork (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)) (.fork (leaf 8560118009301034107016) (leaf 1400875))) (.fork (.fork (leaf 25841543503907) (leaf 32438747504683)) (.fork (leaf 32438613270563) (leaf 58827831877675))))) (.fork (.fork (.fork (.fork (leaf 32438747488291) (leaf 96218878664867)) (.fork (leaf 129204361732267) (leaf 102816082649251))) (.fork (.fork (leaf 129204361715875) (leaf 129205167055019)) (.fork (leaf 129205167022243) (leaf 6862972516324592599178)))) (.fork (.fork (.fork (leaf 8633859947400709554314) (leaf 8633913990596238000266)) (.fork (leaf 1417261) (leaf 26941055131685))) (.fork (.fork (leaf 24741897609229) (leaf 59926403964965)) (.fork (leaf 59926403964941) (leaf 59926672416805))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596))) (.fork (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)) (.fork (leaf 1433647) (leaf 61027123585067)))) (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 97318524510375)) (.fork (leaf 97318524510351) (leaf 131403519221931))) (.fork (.fork (leaf 105015240155303) (leaf 97318524477583)) (.fork (leaf 131403519221927) (leaf 131404458762415))))) (.fork (.fork (.fork (leaf 96218744414351) (.fork (leaf 131403384971407) (leaf 7010555477762724118670))) (.fork (.fork (leaf 8781505959783715651750) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)))) (.fork (.fork (.fork (leaf 1450033) (leaf 35737416622125)) (.fork (leaf 62125695688749) (leaf 35737416622097))) (.fork (.fork (leaf 62126769446959) (leaf 62125695688721)) (.fork (leaf 35737416605713) (leaf 62126769446957))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62125695672337) (.fork (leaf 62126769446929) (leaf 97318524526737))) (.fork (.fork (leaf 97318524493969) (leaf 132503030849705)) (.fork (leaf 132503030800529) (leaf 8855301943827497320592)))) (.fork (.fork (.fork (leaf 1466419) (leaf 63225878454323)) (.fork (leaf 63225475784739) (leaf 63225475784723))) (.fork (.fork (leaf 63225878437923) (leaf 63225878437907)) (.fork (leaf 133603213598883) (leaf 133603213598867))))) (.fork (.fork (.fork (leaf 6863008549520194945170) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568025196665124454420)) (.fork (leaf 93091568025198314593222676) (leaf 1515577)))) (.fork (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 66524279119897) (leaf 66524816023577))) (.fork (.fork (leaf 136901614182553) (leaf 9150449853405433594008)) (.fork (leaf 1531963) (leaf 94902964506261946789871642))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 94905178124558541550665770) (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218))) (.fork (.fork (leaf 94905178115550791936065562) (leaf 7010609527555859234970)) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)))) (.fork (.fork (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)) (.fork (leaf 9224227823600260169882) (leaf 1548349))) (.fork (.fork (leaf 35738222026805) (leaf 35738222026797)) (.fork (leaf 33539064504365) (leaf 68723570860085))))) (.fork (.fork (.fork (leaf 33539064438813) (.fork (leaf 68723570860077) (leaf 35738221977645))) (.fork (.fork (leaf 68723839311925) (leaf 68723839311917)) (.fork (leaf 33538661785629) (leaf 68723570810925)))) (.fork (.fork (.fork (leaf 68723570745373) (leaf 139100906021021)) (.fork (leaf 9298023808194401697964) (leaf 1564735))) (.fork (.fork (leaf 35738356244527) (leaf 35738356244511)) (.fork (leaf 35738356146207) (leaf 34638576082975))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105015911243935) (.fork (leaf 140200551866543) (leaf 140200551866527))) (.fork (.fork (leaf 140200551768223) (leaf 9371810785588751548590)) (.fork (leaf 35737953509409) (leaf 96718788228421268288241712)))) (.fork (.fork (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)) (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928))) (.fork (.fork (leaf 1613893) (leaf 97926681079912863791333380)) (.fork (leaf 97926681115941660810297348) (leaf 117111747322053))))) (.fork (.fork (.fork (leaf 125907840344261) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 117111747289221) (leaf 125907840311429)))) (.fork (.fork (.fork (leaf 125908377182341) (leaf 8412670172896167502018)) (.fork (leaf 7822338331541218279556) (leaf 8412670170696942895236))) (.fork (.fork (leaf 8412670172895966150788) (leaf 70)) (.fork (leaf 198) (leaf 807167736395659413314345648134))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15503794375) (.fork (leaf 15503909063) (leaf 14430036103))) (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 44535120453701) (leaf 57729259987013)))) (.fork (.fork (.fork (leaf 48933703852103) (leaf 57729796874311)) (.fork (leaf 44535120453641) (leaf 57730333745223))) (.fork (.fork (leaf 57729259986953) (leaf 114912455614661)) (.fork (leaf 119310502125765) (leaf 128106595147973))))) (.fork (.fork (.fork (leaf 110514274869385) (.fork (leaf 128107132035271) (leaf 128107668906183))) (.fork (.fork (leaf 128106595147913) (leaf 8560262142083443753096)) (.fork (leaf 74) (leaf 202)))) (.fork (.fork (.fork (leaf 5302231115) (leaf 6107537483)) (.fork (leaf 7181279307) (leaf 6107553867))) (.fork (.fork (leaf 7181393995) (leaf 817072465783336024931681452042)) (.fork (leaf 14698520779) (leaf 15772262603))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 13758980235) (.fork (leaf 15772377291) (leaf 14698504331))) (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 1679437) (leaf 44535388921925)))) (.fork (.fork (.fork (leaf 51132727140427) (leaf 44535388921869)) (.fork (leaf 51132458688581) (leaf 42336231399437))) (.fork (.fork (leaf 59929625469003) (leaf 51132458688525)) (.fork (leaf 59928551710733) (leaf 100344827939109294114897932))))) (.fork (.fork (.fork (leaf 121510062301387) (.fork (leaf 114912724082829) (leaf 121509793849541))) (.fork (.fork (leaf 130305886871749) (leaf 112713566560397)) (.fork (leaf 130306960629963) (leaf 121509793849485)))) (.fork (.fork (.fork (leaf 130305886871693) (leaf 8707854109071898083468)) (.fork (leaf 44535523139655) (leaf 61028197556295))) (.fork (.fork (leaf 43435743043599) (leaf 1712209)) (.fork (leaf 62128917192781) (leaf 62128917192777))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62128917192721) (.fork (leaf 101553310987325458780586000) (leaf 101553901283135817486237712))) (.fork (.fork (leaf 123709085556937) (leaf 123709085556881)) (.fork (leaf 132505178579089) (leaf 123709085524113)))) (.fork (.fork (.fork (leaf 132505178546321) (leaf 8855446076609906966728)) (.fork (leaf 63228026200147) (leaf 133605092925651))) (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 8043744303020015894674) (leaf 1744981))))) (.fork (.fork (.fork (leaf 51133264076821) (.fork (leaf 102762974726248130400632900) (leaf 102762974726248130400632852))) (.fork (.fork (leaf 102762974708232082422267924) (leaf 9003002018649834406084)) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)))) (.fork (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)) (.fork (leaf 9003002018649834291348) (leaf 1761367))) (.fork (.fork (leaf 52232641470535) (leaf 119311441748167)) (.fork (leaf 135804250415303) (leaf 119311441649815))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 122609976533143) (.fork (leaf 135804116066455) (leaf 9076798002144061571222))) (.fork (.fork (leaf 1777753) (leaf 66526426882133)) (.fork (leaf 66526963769431) (leaf 66526426882073)))) (.fork (.fork (.fork (leaf 66526963769429) (leaf 66526426865737)) (.fork (leaf 66526426865689) (leaf 66526963769417))) (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 123709622509781) (leaf 136903762043093))))) (.fork (.fork (.fork (.fork (leaf 119311441764505) (leaf 123709622509721)) (.fork (leaf 136903762043033) (leaf 123709622493385))) (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (leaf 123709622395033)))) (.fork (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 9150593986187843240136) (leaf 51133398212635))) (.fork (.fork (leaf 52232909840411) (leaf 50033349713947)) (.fork (leaf 67626072629275) (leaf 122610379350219))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 121510733439179) (.fork (leaf 122610245001371) (leaf 9224371956933029675162))) (.fork (.fork (leaf 1810525) (leaf 68725987057755)) (.fork (leaf 68725718605909) (leaf 68725718605853)))) (.fork (.fork (.fork (leaf 53332555767885) (leaf 68725987057749)) (.fork (leaf 68725987057741) (leaf 53332555702301))) (.fork (.fork (leaf 68725718556749) (leaf 68725718491165)) (.fork (leaf 105180088500219139439820828) (leaf 139103322218715))))) (.fork (.fork (.fork (leaf 123709890977949) (.fork (leaf 139103053766869) (leaf 121510733455517))) (.fork (.fork (leaf 139103053766813) (leaf 123709890928797)) (.fork (leaf 123709890863261) (leaf 139103322218653)))) (.fork (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 139103053717661) (leaf 139103053652125))) (.fork (.fork (leaf 9298167940976811344076) (leaf 1826911)) (.fork (leaf 105785658223678075989245982) (leaf 123710025195679))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815))) (.fork (.fork (leaf 140202699612375) (leaf 140202699612319)) (.fork (leaf 140202699579551) (leaf 9371954918371161194702)))) (.fork (.fork (.fork (leaf 8265145767599913156766) (leaf 1843297)) (.fork (leaf 53332690051161) (leaf 53332690018385))) (.fork (.fork (leaf 53332555800609) (leaf 106390194929471084095537232)) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471083827036192))))) (.fork (.fork (.fork (leaf 106390194929469984315408416) (.fork (leaf 141302345490649) (leaf 141302345474265))) (.fork (.fork (leaf 141302345474257) (leaf 141302345441489)) (.fork (leaf 141302345441441) (leaf 8302034753247350751392)))) (.fork (.fork (.fork (leaf 63228831637603) (leaf 133606166798563)) (.fork (leaf 133606435234019) (leaf 133606032564387))) (.fork (.fork (leaf 133606435250403) (leaf 133606166782115)) (.fork (leaf 59930430971941) (leaf 107598678076773038304280612))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 107598678076771388835266596) (.fork (leaf 130307497681093) (leaf 130307497435301))) (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)))) (.fork (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 57731273482311) (leaf 61029942616135))) (.fork (.fork (leaf 57731273252903) (leaf 128108608643271)) (.fork (leaf 131407277777095) (leaf 128108608413863))))) (.fork (.fork (.fork (leaf 127008828350631) (.fork (leaf 131407143297191) (leaf 135805189808295))) (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 66527500755045) (leaf 66528037642343)))) (.fork (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 66527500738633) (leaf 66528037642313))) (.fork (.fork (leaf 108807456308923179341512744) (leaf 132506789404901)) (.fork (leaf 136904835916005) (leaf 128108608659625))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 132506789388489))) (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136904835899561) (leaf 128108474212521)))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (leaf 9150666052579048063176))) (.fork (.fork (leaf 1925227) (leaf 61030211084363)) (.fork (leaf 59930564976683) (leaf 61030076604459))))) (.fork (.fork (.fork (leaf 131407546245323) (.fork (leaf 130307900137643) (leaf 131407411765419))) (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 68727060930667) (leaf 62129722712109)))) (.fork (.fork (.fork (leaf 68726792478821) (leaf 59930565189677)) (.fork (leaf 68726792478765) (leaf 68727060930661))) (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (leaf 68726792429645))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68726792429613) (.fork (leaf 59930162339885) (leaf 68726792233005))) (.fork (.fork (leaf 132507057873125) (leaf 139104127639781)) (.fork (leaf 139104396091621) (leaf 132507057823949)))) (.fork (.fork (.fork (leaf 139104127590605) (leaf 9298240007368016167084)) (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140))) (.fork (.fork (leaf 9298240007367613317292) (leaf 1957999)) (.fork (leaf 62129856929895) (leaf 110621361578709332567834702))))) (.fork (.fork (.fork (leaf 110621361574202983892762670) (.fork (leaf 132507192090799) (leaf 140203907735783))) (.fork (.fork (leaf 132507192058031) (leaf 140203907735727)) (.fork (leaf 140203773485287) (leaf 140203773485231)))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 8855513644349823500462)) (.fork (leaf 1974385) (leaf 111225898279995991999184944))) (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279994892218925104)) (.fork (leaf 141303419363505) (leaf 141303419347177))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141303419347121) (.fork (leaf 8892402629997261095088) (leaf 114))) (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 7852679219)))) (.fork (.fork (.fork (leaf 8255365235) (leaf 7986896979)) (.fork (leaf 7986896947) (leaf 8255332451))) (.fork (.fork (leaf 8255332403) (leaf 7718330419)) (.fork (leaf 7718199347) (leaf 916112505662633731795905560626))))) (.fork (.fork (.fork (leaf 16577896691) (.fork (leaf 16846332147) (leaf 16443662563))) (.fork (.fork (leaf 16443662547) (leaf 16443662515)) (.fork (leaf 16846348531) (leaf 16577880291)))) (.fork (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (leaf 16846315731))) (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (leaf 16309182643))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 75566940623010503428030642) (.fork (leaf 2007157) (leaf 68727597867123))) (.fork (.fork (leaf 66528306159717) (leaf 66528306159701)) (.fork (leaf 66528306159669) (leaf 68727329415269)))) (.fork (.fork (.fork (leaf 68727329415253) (leaf 68727329415221)) (.fork (leaf 64329148571701) (leaf 64329148440629))) (.fork (.fork (leaf 136905641320677) (leaf 136905641320661)) (.fork (leaf 139104664576229) (leaf 139104664576213))))) (.fork (.fork (.fork (leaf 134706483732693) (.fork (leaf 2023543) (leaf 66528440377447))) (.fork (.fork (leaf 66528440377431) (leaf 140204444672243)) (.fork (leaf 136905775538407) (leaf 136905775538391)))) (.fork (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 2039929) (leaf 66528440295513))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141303956300009) (.fork (leaf 141303956299993) (leaf 141303956283625))) (.fork (.fork (leaf 141303956283609) (leaf 141303956185305)) (.fork (leaf 9187586568371679461560) (leaf 2056315)))) (.fork (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 68727732068411) (leaf 67627683504187))) (.fork (.fork (leaf 67627683373115) (leaf 140204713140467)) (.fork (leaf 139105067229419) (leaf 139105067229403))))) (.fork (.fork (.fork (.fork (leaf 139105067229371) (leaf 140204578857195)) (.fork (leaf 140204578857179) (leaf 140204578857147))) (.fork (.fork (leaf 138005018665147) (leaf 138005018534075)) (.fork (leaf 2072701) (leaf 114852675792889672658419772)))) (.fork (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460))) (.fork (.fork (leaf 139105067049149) (leaf 141304224653501)) (.fork (leaf 141304224522429) (leaf 139104664395965))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104127525053) (.fork (leaf 9335178535360133824700) (leaf 141304358985967))) (.fork (.fork (leaf 141304358985951) (leaf 141304358985919)) (.fork (leaf 141304358887647) (leaf 141304358887615)))) (.fork (.fork (.fork (leaf 141304358756543) (leaf 9408965512754617893054)) (.fork (leaf 141304359002361) (leaf 141304359002353))) (.fork (.fork (leaf 141304359002337) (leaf 141304358969585)) (.fork (leaf 141304358969569) (leaf 141304358904033))))) (.fork (.fork (.fork (leaf 141304224686305) (.fork (leaf 9482770506747171700928) (leaf 9482770506747171569856))) (.fork (.fork (leaf 9482770506746634698944) (leaf 9482761497348356702400)) (.fork (leaf 3162371) (leaf 3187075)))) (.fork (.fork (.fork (leaf 3195139) (leaf 3219847)) (.fork (leaf 3227907) (leaf 3252619))) (.fork (.fork (leaf 3260675) (leaf 3285391)) (.fork (leaf 3326211) (leaf 3350935))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3416479) (.fork (leaf 3449251) (leaf 3482023))) (.fork (.fork (leaf 3514795) (leaf 3547567)) (.fork (leaf 3383707) (leaf 3211529)))) (.fork (.fork (.fork (leaf 3326217) (leaf 3178765)) (.fork (leaf 3195149) (leaf 3244301))) (.fork (.fork (leaf 3162383) (leaf 3211535)) (.fork (leaf 3457297) (leaf 3178773))))) (.fork (.fork (.fork (leaf 3227925) (.fork (leaf 3277077) (leaf 3424537))) (.fork (.fork (leaf 3522841) (leaf 3162395)) (.fork (leaf 3195163) (leaf 3244315)))) (.fork (.fork (.fork (leaf 3277083) (leaf 3391773)) (.fork (leaf 3359007) (leaf 3178785))) (.fork (.fork (leaf 3211553) (leaf 3326247)) (.fork (leaf 3391789) (leaf 3440941))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3457325) (.fork (leaf 3359023) (leaf 3375413))) (.fork (.fork (leaf 3391797) (leaf 3424565)) (.fork (leaf 3473717) (leaf 3506485)))) (.fork (.fork (.fork (leaf 3522869) (leaf 3359035)) (.fork (leaf 3522875) (leaf 3350935))) (.fork (.fork (leaf 3375425) (leaf 3408193)) (.fork (leaf 3440961) (leaf 3473729))))) (.fork (.fork (.fork (leaf 3506497) (.fork (leaf 3522881) (leaf 3547567))) (.fork (.fork (leaf 3178821) (leaf 3227973)) (.fork (leaf 3342661) (leaf 3162439)))) (.fork (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3293511) (leaf 3342663))) (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (leaf 3260747))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3342667) (.fork (leaf 3457357) (leaf 3211601))) (.fork (.fork (leaf 3342673) (leaf 3391829)) (.fork (leaf 3424597) (leaf 3490133)))) (.fork (.fork (.fork (leaf 3178845) (leaf 3211615)) (.fork (leaf 3318163) (leaf 3408225))) (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3424613) (leaf 3457381))))) (.fork (.fork (.fork (.fork (leaf 3178857) (leaf 3309929)) (.fork (leaf 3211631) (leaf 3244399))) (.fork (.fork (leaf 3285391) (leaf 3309935)) (.fork (leaf 3408241) (leaf 3441009)))) (.fork (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3359091) (leaf 3252619))) (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (leaf 3473785))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3506553) (.fork (leaf 3539321) (leaf 3187075))) (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (leaf 3416479)))) (.fork (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3506557) (leaf 3539325))) (.fork (.fork (leaf 3383707) (leaf 67)) (.fork (leaf 195) (leaf 1138695))))) (.fork (.fork (.fork (leaf 9663807495) (.fork (leaf 10200743943) (leaf 10603446279))) (.fork (.fork (leaf 11678048302) (leaf 12214255623)) (.fork (leaf 12214919222) (leaf 12483354682)))) (.fork (.fork (.fork (leaf 1695751) (leaf 14227767303)) (.fork (leaf 14228185172) (leaf 15033171975))) (.fork (.fork (leaf 15033491552) (leaf 15301640199)) (.fork (leaf 15301927012) (leaf 16107233392))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16643981319) (.fork (leaf 16644104312) (leaf 16912449543))) (.fork (.fork (leaf 16912539772) (leaf 17046757502)) (.fork (leaf 12214255627) (leaf 12214951990)))) (.fork (.fork (.fork (leaf 12483387450) (leaf 14228217940)) (.fork (leaf 15033524320) (leaf 15301959780))) (.fork (.fork (leaf 16107266160) (leaf 16644137080)) (.fork (leaf 16912572540) (leaf 17046790270))))) (.fork (.fork (.fork (leaf 83572547584016) (.fork (leaf 95667175669776) (leaf 100065222246416))) (.fork (.fork (leaf 102264245534736) (leaf 105562780467216)) (.fork (leaf 123154966773776) (leaf 131951059927056)))) (.fork (.fork (.fork (leaf 138548129792016) (leaf 95667712540696)) (.fork (leaf 100065759117336) (leaf 102264782405656))) (.fork (.fork (leaf 116558433779736) (leaf 123155503644696)) (.fork (leaf 125354526933016) (leaf 131951596797976))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 138548666662936) (.fork (leaf 139648178307096) (leaf 100066161770526))) (.fork (.fork (leaf 102265185058846) (leaf 123155906297886)) (.fork (leaf 138549069316126) (leaf 100067235512366)))) (.fork (.fork (.fork (leaf 102266258800686) (leaf 105564793733166)) (.fork (leaf 116559910174766) (leaf 123156980039726))) (.fork (.fork (leaf 125356003328046) (leaf 131953073193006)) (.fork (leaf 138550143057966) (leaf 102266795671606))))) (.fork (.fork (.fork (leaf 105565330604086) (.fork (leaf 12214460470) (leaf 13893025846))) (.fork (.fork (leaf 116560447045686) (leaf 123157516910646)) (.fork (leaf 125356540198966) (leaf 131953610063926)))) (.fork (.fork (.fork (leaf 136351656640566) (leaf 138550679928886)) (.fork (leaf 139650191573046) (leaf 105565599039546))) (.fork (.fork (leaf 116560715481146) (leaf 123157785346106)) (.fork (leaf 125356808634426) (leaf 131953878499386))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136351925076026) (.fork (leaf 138550948364346) (leaf 139650460008506))) (.fork (.fork (leaf 131954281152576) (leaf 136352327729216)) (.fork (leaf 138551351017536) (leaf 139650862661696)))) (.fork (.fork (.fork (leaf 15033172047) (leaf 15034081376)) (.fork (leaf 16107044943) (leaf 16643981391))) (.fork (.fork (leaf 16912449615) (leaf 16913129596)) (.fork (leaf 17046683727) (leaf 123159530176596))))) (.fork (.fork (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 125359358771296) (leaf 131956428636256))) (.fork (.fork (leaf 136354475212896) (leaf 138553498501216)) (.fork (leaf 139653010145376) (leaf 131956697071716)))) (.fork (.fork (.fork (leaf 136354743648356) (leaf 138553766936676)) (.fork (leaf 139653278580836) (leaf 136355548954736))) (.fork (.fork (leaf 138554572243056) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 5, 17] (by decide)),⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩,⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 21, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 13] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.upC 5 1 [7, 13, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.sepC 7 (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 7 1 [6, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 41] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [13, 1, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [10, 9, 27] (by decide)),⟨(m.upC 11 1 [10, 9, 43] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [9, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),⟨(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 14, 28] (by decide)),(m.upC 12 1 [13, 14, 44] (by decide))⟩,⟨(m.upC 12 1 [13, 8, 28] (by decide)),(m.upC 12 1 [13, 8, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩⟩,⟨⟨(m.upC 13 0 [12, 9, 5] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.upC 13 1 [12, 15, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 13 1 [12, 9, 29] (by decide)),⟨(m.upC 13 1 [12, 9, 45] (by decide)),(m.upC 13 1 [9, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 30] (by decide))⟩⟩,⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.upC 14 1 [12, 10, 6] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 14 1 [12, 10, 30] (by decide)),⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [11, 7, 31] (by decide)),⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩⟩,⟨⟨(m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)),(m.upC 15 1 [14, 13, 11] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 7] (by decide)),(m.upC 15 1 [14, 13, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [13, 11, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [13, 11, 47] (by decide)),(m.sepC 16 (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 16 1 [17, 24, 0] (by decide)),⟨(m.upC 16 1 [17, 0, 48] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [18, 0, 48] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 16, 50] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩,⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)),(m.upC 19 1 [18, 17, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [18, 23, 3] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩,⟨(m.upC 19 1 [18, 3, 51] (by decide)),(m.upC 19 1 [17, 23, 27] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [17, 23, 3] (by decide)),(m.upC 19 1 [17, 23, 51] (by decide))⟩,⟨(m.upC 19 1 [17, 27, 3] (by decide)),(m.upC 19 1 [17, 27, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 19 1 [17, 3, 51] (by decide)),⟨(m.upC 19 1 [23, 27, 51] (by decide)),(m.upC 19 1 [23, 3, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [27, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 16, 52] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩,⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 23, 17] (by decide))⟩⟩,⟨⟨(m.upC 21 0 [20, 17, 5] (by decide)),(m.upC 21 0 [20, 17, 53] (by decide))⟩,⟨(m.upC 21 0 [20, 5, 53] (by decide)),(m.upC 21 0 [23, 17, 53] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),(m.upC 22 0 [20, 30, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 6] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 18, 30] (by decide)),(m.upC 22 1 [23, 18, 6] (by decide))⟩,⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [23, 30, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [20, 18, 6] (by decide)),⟨(m.upC 22 1 [20, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 0 [21, 31, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 23 0 [21, 7, 55] (by decide)),⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 24 1 [25, 26, 28, 16, 8] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.sepC 27 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [25, 31, 11] (by decide)),(m.upC 27 0 [25, 31, 59] (by decide))⟩,⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))⟩,⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 31, 25] (by decide)),(m.upC 29 0 [28, 31, 21] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 21] (by decide)),(m.upC 29 0 [28, 25, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 21, 13] (by decide)),⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [31, 25, 21] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [31, 25, 61] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [25, 21, 13] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.upC 29 1 [28, 13, 61] (by decide))⟩,⟨(m.lowC 29 1 [28, 31, 25, 21, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))⟩,⟨(m.upC 31 0 [27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.sepC 33 (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 37, 49] (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 34 1 [35, 50] (by decide)),⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 3] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 0 [37, 38] (by decide)),(m.upC 36 0 [37, 44] (by decide))⟩,⟨(m.upC 36 0 [37, 52] (by decide)),(m.upC 36 0 [38, 44] (by decide))⟩⟩,⟨⟨(m.upC 36 0 [44, 52] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 36 1 [37, 4] (by decide)),⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 53, 5] (by decide)),(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 35, 47] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩,⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 41 0 [43, 45, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩⟩,⟨⟨(m.upC 42 0 [40, 46, 34] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 0 [40, 36, 12] (by decide))⟩,⟨(m.upC 44 0 [36, 60, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 44 1 [45, 40, 36] (by decide)),⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩,⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 41, 37] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩,⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [44, 47, 13] (by decide)),⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [47, 41, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [47, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)),⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.sepC 47 (by decide))⟩,⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 43, 39] (by decide))⟩⟩,⟨⟨(m.upC 47 0 [45, 43, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),⟨(m.upC 47 1 [46, 43, 63] (by decide)),(m.upC 47 1 [45, 43, 63] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [45, 39, 63] (by decide)),(m.upC 47 1 [43, 39, 63] (by decide))⟩,⟨(m.upC 47 1 [43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩,⟨(m.upC 49 0 [51, 53, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.upC 49 1 [53, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 50 0 [51, 48, 34] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [48, 34, 18] (by decide)),⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩⟩,⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩,⟨⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)),⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩⟩,⟨⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [55, 52, 50] (by decide)),(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 50, 62] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.sepC 55 (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [54, 63, 23] (by decide)),(m.upC 55 1 [53, 51, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 55 1 [53, 63, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩,⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 0 [40, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 58] (by decide)),⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.sepC 59 (by decide)),(m.upC 59 0 [58, 51, 43] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 59 1 [58, 63, 51] (by decide)),⟨(m.upC 59 1 [58, 63, 43] (by decide)),(m.upC 59 1 [57, 63, 51] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [57, 63, 43] (by decide)),(m.upC 59 1 [63, 51, 43] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩,⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.upC 61 1 [60, 45, 29] (by decide)),(m.upC 61 1 [63, 53, 29] (by decide))⟩,⟨(m.upC 61 1 [63, 45, 29] (by decide)),(m.upC 61 1 [57, 45, 29] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 61 1 [53, 45, 29] (by decide)),⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.upC 62 1 [63, 60, 54] (by decide))⟩⟩,⟨⟨(m.upC 62 1 [63, 60, 46] (by decide)),(m.upC 62 1 [63, 60, 30] (by decide))⟩,⟨(m.upC 62 1 [63, 54, 46] (by decide)),(m.upC 62 1 [63, 54, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 62 1 [63, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 63 1 [62, 61, 59] (by decide)),(m.upC 63 1 [62, 61, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [62, 61, 47] (by decide)),(m.upC 63 1 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 1 [62, 59, 47] (by decide)),(m.upC 63 1 [62, 55, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [61, 55, 47] (by decide)),⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)),(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))⟩⟩,⟨⟨(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide)),(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.conC 7 (by decide)),⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 3 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 3 5 (by decide)),(m.bitC 5 0 (by decide))⟩,⟨(m.bitC 5 1 (by decide)),(m.bitC 5 2 (by decide))⟩⟩,⟨⟨(m.bitC 6 0 (by decide)),(m.bitC 6 1 (by decide))⟩,⟨(m.bitC 7 3 (by decide)),(m.bitC 9 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 9 2 (by decide)),⟨(m.bitC 9 3 (by decide)),(m.bitC 11 2 (by decide))⟩⟩,⟨⟨(m.bitC 11 5 (by decide)),(m.bitC 12 0 (by decide))⟩,⟨(m.bitC 12 1 (by decide)),(m.bitC 12 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 12 3 (by decide)),(m.bitC 13 1 (by decide))⟩,⟨(m.bitC 14 0 (by decide)),(m.bitC 15 0 (by decide))⟩⟩,⟨⟨(m.bitC 15 1 (by decide)),(m.bitC 18 5 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 21 3 (by decide)),⟨(m.bitC 22 0 (by decide)),(m.bitC 25 0 (by decide))⟩⟩,⟨⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩,⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 25 5 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩,⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 31 4 (by decide)),⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 33 0 (by decide)),(m.bitC 33 2 (by decide))⟩,⟨(m.bitC 33 5 (by decide)),(m.bitC 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩⟩,⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 36 5 (by decide)),⟨(m.bitC 37 3 (by decide)),(m.bitC 39 1 (by decide))⟩⟩,⟨⟨(m.bitC 39 5 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 45 0 (by decide)),(m.bitC 46 1 (by decide))⟩,⟨(m.conC 4 (by decide)),(m.bitC 47 1 (by decide))⟩⟩,⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 51 0 (by decide)),(m.bitC 51 4 (by decide))⟩,⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩⟩,⟨⟨(m.conC 3 (by decide)),(m.bitC 54 4 (by decide))⟩,⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 56 0 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 59 4 (by decide)),⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 7 0 (by decide)),⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 26 0 (by decide))⟩,⟨(m.pairC 2 1 26 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 38 1 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩,⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩,⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 2 0 59 0 (by decide)),⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 0 26 0 (by decide)),(m.pairC 4 1 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩,⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩,⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 11 0 (by decide)),⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 28 0 (by decide)),(m.pairC 7 0 31 0 (by decide))⟩,⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩,⟨(m.pairC 11 0 26 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩,⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 11 0 61 0 (by decide)),⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩,⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 31 0 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩,⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 26 0 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 31 0 (by decide)),⟨(m.pairC 26 0 38 0 (by decide)),(m.pairC 26 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 41 0 (by decide)),(m.pairC 26 0 47 0 (by decide))⟩,⟨(m.pairC 26 0 49 0 (by decide)),(m.pairC 26 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 59 0 (by decide)),(m.pairC 26 0 61 0 (by decide))⟩,⟨(m.pairC 26 0 62 0 (by decide)),(m.pairC 28 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩,⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 28 0 59 0 (by decide)),⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 55 0 (by decide)),(m.pairC 31 0 59 0 (by decide))⟩,⟨(m.pairC 31 0 61 0 (by decide)),(m.pairC 31 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩,⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩,⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,46182978195466,81367350284299,81369497767948,310099059052557,327691245096974,362875617185807,433244361363472,362876690927633,433245435105298,362878838411283,433247582588948,433251877556245,50583172648983,59379265671192,332092513292313,340888606314522,464033908625435,393666775060508,464035519238173,367281180872734,376077273894943,393669459939360,499222576205857,376077810765858,499223113076771,499224186818596,62015180838,62015639591,57718050856,62013018153,178140481753131,230917039886380,195734815412269,230919187501102,178140479787055,230921334984752,230917037920305,459649822396466,477242008440883,512426380529716,442056560644149,512428528144438,512430675628087,512426378563640,21208928313,24430153786,28725121083,24430219324,28725579837,398961164933269543421546559,58794086464,63089053761,55033827394,63089512515,63086891076,34536232497912903700550,178141555494983,204530908565576,178141553659977,204529834561610,169343313154123,239718501879884,204529832726605,239714204815438,486040249208911,459650894303312,486039175204945,521223547293778,450852653797459,521227842523220,486039173369941,521223545458774,21745864792,29798928474,21206896732,32174977212080062009437,208930565886046,477245766996063,543217001664608,477245765029985,490439904563298,543216462696547,204533591281764,208931637792869,200133397287014,270504288948327,490441517404264,486042933760105,490440978436202,230925093933163,244119770468460,230925091967085,512434434576494,525629111111791,512434432610416,508035312357489,525628572143730,543220758188147,244120844341364,239722258862197,244120305373302,525630184984695,521231599505528,525629646016633,31947657338,33021399163,31408623740,33021464701,31946543230,31945494655,33020809344,33019236481,26576785538,22281818243,3664450022650534889795930886276,66311590021,67385331846,65774129287,65773605000,65772556425,67385397386,66311000203,66310475916,66309427341,67384742030,67384217743,67383169168,60941766801,60940718226,56645750931,302267762492004626020765844,274910391472277,266113224183958,266113223659671,266113222611096,274909317206169,274909316681882,274909315633307,257312834621596,257308539654301,547622564827294,547622564303007,556418657849504,556418657325217,538822176313506,266113761120419,266113760596132,560817778692261,547623101763750,547623101239463,560817241297064,560817240772777,274910928015530,274910927491243,274910926442668,270508584964269,270504289996974,560818852565167,556420268658864,556420268134577,556420267086002,560818315169971,560818314645684,560818313597109,552017925607606,552013630640311,379611858025047785011482809,3723878398533908715133967536315,33945864616760112255166,295012731564574974149791936,25962752021863252519119547878772930,2476109802223759500190707257539,27451673835331179581638,394127675786517427570020553,2047355393945470920762701143535250233823442,311907879299243541086212308,23909610725211147210965,2416152791,4026765529,10469216474,36780085468,38390698206,40538181856,44833149154,3490025700,4026896614,37853958376,38390829290,41612054764,45907022062,129756600832239,116561923903728,116561923379441,129756063437042,129756062912755,411265404080372,411265403556085,391706724319651455163306230,391706724463766643239162103,33650680691584670011640,31289353326164871090425,33650680682787769553146,33650680691583862575355,394124871286943072905269500,33945864629959086248189,200133935993086,472847183614207,481643276636416,468448598135041,226526510551298,508035851194627,516831944216836,503637265715461,516832481087750,508035312226567,25962752060549764190503219527389449,2525699939344351588937154597131,25962752079892577304348280902127885,25962752060549764262585005237047567,25962752079897299832976133247766801,111413072146,101210296595,229719520423821942130184469,110874169625,86178107674,3050428136091370625695794991387,220047817025446136090661148,37635807919851809476894,379619974628471217820340512,305892768649057683332469026,2079954478262363281442927644963,2079965361398734984301899256100,111947714856,111411237165,86177911086,3050432971794649084212494340433,6302379016025645792332248307234704920840798192581471801685,20203726429766389912307142815322459,114094936418,25070326037989090763931326180462951,763345969816034519142784738221730745060093661128888714,494455678061052546466845070,2525699944067294602927847412112,115708039569,23041778044314926414897535674814867,1388516236492808313351990519526440697008533,2367220645020199975997378335210,295012731600610359648588268,4100197654363700845708936090093,2060145022143449308805405741550,117296390357397353511685126152612004619517305623024,2476152119350389026202514690545,2476152119350389026210031047154,2139382855178826834701491671539,6302379016025645792332248875270924422876528070210715554294,2436553755900015486631912182263,1802657115288844375937653608952,28162495489786202235801517603011250810741113763804173352933087863504703999]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 269442896795993706563782156395519179164119799966132151559633065982769882627203654267298186137232664021666129000322455066880583809778685207921765733131396637282881249364087402132748362525305659034198286819459953823561532413100951349298924102683184367155969523066355472965378888615020451165611821614789294722982364165101585807704935162203608563635289136018598216997620879464526348914481038728372393038906975082238770133056466667924318184315262144037412320834828564212682883936129445971844904988011532177751869011837270350509854474238744579659071150205008349024560082122488873592841782258055777823281432574186058414871727204178524480874879406219553184837809704952053144229662423667382017041057306403487581095687077497333579261323733690644586493924067525947740287777021010328556236364502707366260292065324941016488570654457463058049002537020429653918234968743045574478441996291325168045219546526676316958906291649703386058466706383833892268637665562912999427922975256432709355940892399357682457761359800445853224546817310102641636657863436857577392258052747210863306044533132051382284795016252938924739876063976959848168012564211837196550661413025485234751608355791765146810424475690457608265346336659672230747673436803070257246554697921574201966449613805993332825408422787369349822897806314501950065704735900962291721774029830603664599072407105792952391824794102832786775093534016536999525764609480882440235546213376836791632911989501747360348713167290917669695627490521441269638270510797948029971986276411328107699234276710633237183066731569282831019482619327940378600709746354331184004523122713899124381689915790284551617945049003099644158031299310688683684372828235167354502817461408166060551245852659869603240887349924345961927987214579960112351189048482086311218006723625260917351920779035206812655895881425633407665985370759216490864424369426876140278440189585634569009382688280648078550513429911546555456657788937771475584966796266364594631476184174270061426759844827152656430914798425490796059127087733714605870884256071672337557448549416131980351252113734409367431937760164917931406933720611817783504654978672145443228452693848291040579536008642843665501574325510566817920802272245731475284351925230552224105045433923433037321212529399819445861152567516164065686333841591806145678245121726819290819397382565533697111093501508194119278813116072558631870784352242473025523525529727087956175179052253762114136035168529837181773710963528235161909639418899933676406417995680972234193738237879263232454658997209165364679779972545158662137866825138404278097823672051841887910771318486205417728255146945752974554372571373572729919617838885706890344819657747679069289601846486167570441403659756829211670084908604099803600411168121246935345946083269755107774254185966453778483461797819219450500737899592884939727382670323437359525174748474311182603694417796199880882361556653648423623659791985748205981534171290292863917481744019640807209782352300912160701537665579651211857802146369719359752380173251976966970492410377982741593608694333608001820126598695632829113806651664660899000311610691132384249410323884069800043132281874579388113317164160529416145584381984347423946417738355875580402954757505195473236118007953890486157505813786549704556124833187660077151757950468086518025638933625742112506638295043065964846552390847120767520992564496206203931821774768409657255970143689928442739088572897128277183462426644972940031186493238933636533741336652132430914811271865878048008729172982626976595918211558096579591993346813741977150478457725323283141109468658096465342744889931360825699537336432802862158908021781545664904997969584993587769413684380823224676712363494444217014989211427361248399490740479042767461432409137393226240117217487758651799972204538949836832159713361123976923121454156235860428788332603556245096673692490925877349767384653848748544328633144658164815687407311302217598830117890)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [113021456950,82956423735,116243075651,301056917940763964056212037,6302379016025378069052332198330103261095612971787744612941,2416744296976998214624686019151,291385511383846930658562643,36750364204313750999637,85080409585223917500413821525277938262,278084965896596592349352536,2228553225847193157073919119962,291386101679666085457367644,3060342529211794655077981491805,2198811229291259196762999067231,2416750342639168027681126224480,102286266977,113023685218,102284431975,3773395991840173693419877044840,696981374102783336584288512231770890441321,2466273990020326973536880857707,696979375635865440794415236090395668845166,478750269027835068952154735,304681923214942141158134385,484784271504135513069195905,23446762641284667271572897463931530,1176138162766888997800771006289238808531605,3819501137640592023,9220600760447984334430133348016086413487491224291411956381,340180125056716757179786569046828689684630977370309526157919144704361386611361,574752334178395377307116145930586641301429215627219731,22473206980309387091223429402202907,2198811231504886504404969624348,184103351417151874744508335306725004070,113022505767,2466236504464184582819367490345,470287788290532664729211691,105505985324,36750364151517326021421,470277161668759962972721966,67797605706495997883648211980384342834,102283776831,3773371812585659403319760786240,302266581756288517379789636,70456386216624327301416111297609929541,3763492480381354750471275680587,111948763982,37192869928888724755280,301056475002715806500066130,3050424501049752422387882791763,102286005077,3773395998924588214412358718294,111950074712,4129922732009881355041239864153,102284039002,3773381483992414502928971338587,299841940742071140746957664,1137445807864614400811235408148923300370689235968201575,299846219936483630902154115,267199467422737639361155973,270827277899249654620296071,49819787743150287956731773939560556962089659131283432683246479,408123701191887158941546692160073112258732643150315757263456211933,10385831768338971542009828030419935,70713856940144014880521466281080444055033291325589364535137258,9612992882125851380095328650507417194040223086798672905296455155548645835065954728587865314431980,70273707383883850673506497736150333871454398123041664789002587651906831490953162534054747847646123007]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1227563092385750539041664126857844096309041963405548705567090366860485380241708201703306794833530696061072146882313090914406739839083107505690237920573740177856952293974100964239610417161425450523868745986716605704698923855900072333314066148562024420411701349175582250364016089488302547816737542087910849420871469753943189322523436698609562072224644857093207492579764328198011185795978962516192694779355077910315431598854590705249341471918760586183799655957378680912866970067071929003640628225115306275757744474122495711199565792620993675649468865634654318460112095952381011351544604039433628911276841219610618751135434319481561625684121160633732249736795510538617233686484163945394821473331079733819567965773486534004230243902505359302117362820331462300399245281291069214524114234334529143826630914810001050458200904521062741786850459075260295195279083298972442243251461550877947301685073158343864295632809278644498267310207824870498448687905280205685758599227075927129411493043182235110454094501084471510572411010967301269943378405884571104313042285722855006447597519852897197873477586651467850660080705480769395814003030411136096992717895102019532370717929940456444656463069782336220681735609002057470959935011266069171980078206334545927071596344975458490629580416580265623592314519165781730465321617106829409155287819458299389634984953012059486694314951806146167087024434638390621282786573408283220421008129023064443257986938494514413715719680272359310464631779665203457016584730188420719636479455725922641205866819632876956513139464078603570083617131410569790843105833871333579992017646973021333381985165895521239155959460651570422575673287697565293860821129430898317228570195989601853883953268759822536456752991414645747905110659062746069427244688197798506366596150638975476069217235167819729680808420373994202942543873716733220629495473331284445776135652289491285414241331118792439865213245798536178485409315100898379531592777351695159415638403427164566420730982763912303687911958728381584129652984287232116915939474009430522077068200813154804911586147982448620059243214305898363255487540525671197593793483045189993483718012636705807496479972483115875115837178341484923924724872301914253657533791376440526869962778533102455131351851324299109620597822125463723468917164869748900023001710209144706907385672729775896127263962179086106448183589400159282403716715353934952592591651269751891826056421055959133318552980044497113798737663519496005267670924561248711943504624842414124857266781815067375536226296193304716121991452132147598899197533483871405410592329004101944643071843675460749337312851812138191560317956430355403856941135128235349254456031433355853311558703307352273151068205069999916299517163147593334495585660324968923058694323703259132207212212074116824699806431671204654438449296594395302042616550733885044107347768078909623521175894556921059015792598060812089042891878578674485860116611492090730511616497209009686225254683441275354351937496805025761999182190202616126192908210474852698081)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2357267556681259363553881134159,1881880445346907620353327535184,46773449806549502104435078530350984275945695024392,2139382855178826834700954801420,1733320387077744279796490442062,297430878405763610013013330,3050428136091370625695795516755,2466258269556876850357010634078,3169281252668854067275066938719,301056917670477607735072136,24339961177118580650671964993721737,51627593042941652016716481299285708768972310344804988719896038,1822452069906183584195434550759,1733320387077744297390018794984,696981374102783336584288512231770889917930,26043228021892487421968038046602737,3763492480381408740881655830002,302266581756288516842919411,3050406367162458202950262494709,2476152119350389026202514789878,25475914766626949163754738743678456,30830530399284500837764638853993977,3179170265135377921183987668474,308312391481982579375969787,4120019211105230444888229418492,301058836456188620449814014,24989077542822864908519858592585215]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 2267278801784600417669072483660959265665461386732539944011174089294306053102507103736119807006874569927329067786298149882215096675370678919331586518336249933592610724988271267729630404069796851140094306072812412542906387409831611963717478565310608948787079391309136283710720114042049425524727312880424110865332432975949934937764514864921953681748456923649270065297234910313986243237605472458500236367686513149485077073673221043410217523999055279619814535214380231393515450762920983342623699740367843198587884741071070064143901475806262411692521903755704420250841846720746667431354856221407629126184047481680324439502208108252567416692644478849384151352229674817210844193794766993056609126706537375115399876250600728121783167506181210198575246781825066392597644657180297822321352436746310700568791737603536648565242395835961860013238533316253717322217331881651822686794839790909414948148749950339281653217153677875821761766745557783537512721286156648614817819782257733933735134843582018774508144921533585141015301811336422728468822975226978648762097108707213084350491486964956622447353319676643057056005560635312432919803780956757019618807109264215158630435549084498695074791929035575793342315839243793213553568882163060079043496537675296939480414678098127862854458156907988829208754150319784325848795284322281167468935243625701190889742089097825261598406750388125790715611637536293749061410658156056119446548718751312765986158901182799465821777320084592012354160322578278143223968743907263322312486995565691224861858785252791255478781099496707880384670140098216996433360804898405858017455671638094132775732152534948233523598705241342165048510375718444307515971388884937113969513275600866537296121613047937438963468518765581147003764583682542988090965747877635424879086847990953113177260673990566385117827657705406258234638910551081860634800766470524130531897075169984055180317400604564177375905673780649655473470323831842838349049727693994201660599523782547980807428638951851729667938983914967953807254546546395692902570164038340505798372292321299286741239057537767415229302476389030795617413862456709718227412911598148625892626746861485814530145688406920199175345894227912747334539344558269825393061327854055758070280813464276658247125035535473180147755695696626182921109289830999056578397022824142848512320645097697407087017478179105900619698751711441481291690078169980148302004451807303659465367607647071495111810353228654679770843444430472653664460827821850798562763042292112540679589063577100188261771348397899923061007354397388278126280383040525237097932821837255734451474923737992320042432007935454216926628487699340742117793332032891123311095656586624155392862826964213222025448783876267990456123131249459959094010295936441589882954904412382461073350821735318147496823934796339274644638290659226596808126337615144924777399083548625177654736244101435493009)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [70456386216624323759461067773664433667,111946929668,372358007887384040822150662,115170383367,3050356800613450082208637425161,4129908215306549972306515072526,479948568225676996370372112,479958604479581744309409299,70457359891139638563532955323616925206,110873777687,696975387951878086046353748768250269406744,116242683418,3773381483992360453135567296027,30506011840789780536677421982455324,114097165856,37635771961429442106914,3723878398533908688737902827045,116242880038,115169990184,3060318349957280364977865233961,25962752060549764298616000473765421,696979375635865440794415236090395400508975,301058541308290038167606832,2292419178002394448254877134422637060822583,3109780340941191465814249510458,111947454011,3050424501787622185336264857149,2476177510334501825987165656638,114094020159,113020540480,110873253441,571742174032912832430850755511723606808130,241814238730091270764697155,4169536812676645655884194387525,29856974723799011120428926998320711,372366714822651027402135112,372367305118461386107786825,116241765962,67797605706496000835523644320311875151,163514598081719703039442600895734027858,34831632655246777521750,1328621887211119427156409740855590621222490,3050424501049698372594478257757,18824344290380910050531342291867232,696981374102832873528673041276833650185829,252695751842387430690395751,301057360662648111433389675,489630011036498777707058797,3723878399124258614864468776560,32470161148251430590066,454574999821002989960435316,29856974723800339718409370964760181,379620269776376397172643446,37192743583977506772600,696981374102783361978372380764608531011194,2545476756236518946122540258941,33649779844097590302335,35420667275173707650689,26861378024972473800325,383168100815253521239532163320635263188547134939371144,220050178208687569570338441,220045750990090086726932106,33059484033738884519564,4540129834176255630,23909772878986988361359,32321614270791040505489,3763492480381300700669818607251,25962752079892577412450068075026068,37191554706249824999062,34240472037204135483032,2139403409131531717223161403033,37486702611429177890459,470287197922664710911760029,459410703171527897864083103,2505892906980809658449489991328,295012731564574974148908706,2466254643221815541284275426981,2377133843235266642089476822695,301058983453612274676864680,308312538371300049725101737,278084522940498861035820714,2377115705658155273133265458859,2387030109256474003178350384813,2466258271770738340771894335150,2515764992124405432542895478447,2278072040624486938961631712944,2387030107042288224993598445235,391706724409732243803739828,3763492480381408751883483223734,33945288098829181195960,34535439789602838222521,27451890065298370401978,34535655962384952006331,30108185121534821668540,31584104822205691008701,36159672105764133967552,406215605132538870822868673,442485446296811935570007746,319167042423477278177629891,324003335781555780356019908,442485446314837330271344325,20203726411630140876307549545764551,308308554216915279507527369,272040779628476411782600394,308303831273901288814712523,253902021312832249476519628,406213243949297436000261837,372364058473490014717515470,3723878398533908715125376587471,3763492480381408787059264886480,3109856503562975099229216085713,35049271596843900279592537636476626,493256788495342665231177427,493257378863210619048629972,4209126711137056274081923864278,113023030999,104430278360,105503954649,475123491568991181428037339,109798790876,282920816586825333967886046,282920816586825330209789663,282920816586825338262853344,282920816586825332357273313,282920816586825332894144226,282920816586825340410336995,34536232493508948858596,2515777080644479543923351164646,2317687329479345270425801922279,30255578934535570724584,34682797512225863112425,4863988756925355756,26861305962983342151407,26861594193359493863154,37339633152164432025332,20284796639806441709955100874315512,10385792168770284589557585189574395,4169536812676645655879899420412,295011403236843491831715581,35420883269812655396607,166173459780896683451945461498086233856,1733320387077744306186111588098,305893801810869576514279171,35569448322215824234248,285340734711818994744170249,2099766355036785520742294558475,2060145022143449308805405611788,2525695107773648276458404779791,34240472021809630517011,26043881732822558899625518589286164,212695952162173332051800077193016940309,20447046011897116604632826269275927,34240327906621554661145,252573927969500865507000674673435219739,270825064199759061132023581,308308406480720952520775454,3486308759976618438091416278815,3773396000105323926129932506912,2228560484715800079741590738721,85080734133505068915752721102109677348,37192960029468036306726,249913038346299138246847887147439757097,167502525477800362327216208234809530156,155537688445777277236316439441303082798,460619628919076135833966383,696981374102832883205835612903788915726130,302267467019820483630143284,2416739461273719753907621893943,27156778182317086840633,268409573888093161519683387,2545499734240176183113789085501,162184639830051325739460439622682810174,308313128739168002200246080,1388516236492808304884934251011050584086340,308312391481982578569746245,308312981921943310526551878,34978161647371867461447,2416739461273719729718365951816,1388516236492808267406315291435916861314891,2238410805652363463629657446220,270827721143586542874302288,28337333651061303842641,18093969492134259008233877681739602,1388519560130853821529954436256943968491347,166173297343346817027320409715485775700,2099788120866915185882015340373,696981374102783355927101626065837685741398,308312391481967185406957399,2545509405499051036976123713372,277154422952952319775224271699651991392,250569863037254002317148130494045099873,77103986340849304360926145442464536418,253227345304788505297110627480798631781,3763492480381300674281539540840,24989077562165678022353925388539753,10385831797359241744817104956594027,36601709328421623699309,37192005138780329482095,2971262829455368706821523380080,3921925832277013384419533461362,34535493832798366832499,95841589108,2292346735076584550212145894468149568477046,26043881727984345999176293940336506,27599608148458812938108,317309547632615659758158690172641915485339541842368385,3050424501049698372588841572227,2832520458062155433599218325381,26043881727981984815934859117729686,22392978635996709780170508754622360,1125473186273193690495435806302118689965776031868655518,696981374021624002115848816784934402693027,2307797108824745428883355670437,18662045389796671400375771056510886,295011108088942715088803751,275661947511497510402856872,85080734133499023252970383310096603050,2218658173031576147489583732651,2436553755900015486630301374380,27585275530803593029029814809532334,158193547932356048453638219116404479921,2238421686427551918456736683954,18661936408756235285416537702995891,295012731672674566862411700,295010370201160965587343286,1328615238961551985239942905657546675787703,1285058431381396638246241118079570639787966,85080409585200949090504828480282990535,2297893588806168727225953851336,276876482852898336196401097,144902403789428975968465208993814091723,15173045020098098819350955460073422,36455018197933184128976,285340734711792596531976145,167501795152571698843898967619329726418,2228552013231916634714707072979,277154422952952319775224271699652515815,35126023839124121130986,32764840562511371802604,25962752021863400093072131648690158,20690504250582622887026122622179311,46773628212527706754082531005969578700744889145329,2179001774795568621825156585458,24989077512599129068293971209983987,20447154954256206821151155791468534,295010370201167567220512759,34978918342278345529337,2476109802076023400422259464186,1295952782168907747749968567011926811908095]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 94307142205312427024743145079002198160011486518469079183623791850871365863008936298426962187571674688404398536802687040197515429813064689264720291933668226041153845708862312004683169086981032415905654361493685480902519342024174339722959612588390307973151761259411696825225779815463742048211038928744187015201574497062551410917429235909113669196744334122671882006255758473955651161162667314580390539861579625932830755178089246729096413705714402722429462304806184937545464578767677265483311136190011414705796637257755420116481744281966073891430376987530185342469607397676235981520377345957820493897708495282956830973514719974263117859973112356351403804844078959375395365580208660643573398139296984022439799122625796687245844931971394431653035468409002191492655895199513666854685084721410077140059348047307374457520802702867693066971981662673395431069736527707131370013858900872058275424843319798166576627189289872828575418184309164349311965805683814293559062069657092357892269383922016445924858071246328983426566330166890524441225247090023474344723625393455188441383936424486770328709381220069472338967513684061245988265107166109532271315256606856681844209027738365606680505356586394135506574220160632353380723442373466995297758487381548166540099401907719161040267208463333021889080219156828832793136426036818706295628298566263375856704493553542231772901798139027925557038300069821485908408885119449607986286637727372813643716529712789615917525516960573874637268434661837244461279160049379750373025223897813974489355549284699440743042276223659811217080216875197712565414577925975060973967812838598089259591269734601588580723044171834883150141579977722235033619779238335998765061729645443837840306303812466870666354885321390107304042368622932623249139112053404134234121435965690381289128277636605787559145665079299489675027863599484639067304627828693133668364873885871044064830237171078147842221030204979941263205634575253362570504287092238831079709048468594829934361998515297544346277632157678021496270360800646907416343226188301419056147971262625493068595269190732218988288062326660741004222916245947690296977010737509343129325306681844185746350801962447044366398023147573544919531230871343281531955956831385602456022911309213069008251820250711178912698214430577129553854758269862771002687142777802546125549477798533196888791655309700289360137514570521077783542444515890923492090811614411010216467141008802265428830919108277788804364243927658250687413325955424609564601285652138910830152051609868924408596776521834824082864428277809029991221723226577517930489188136913603639705274042976309463963921204069945257661028886290109053240589270814622680720024370418558794468839597369870121744629153293026554519848052066045248542404780173036720226939928895514010086412462154829141472702607175382904937490338335581273467995269999911087445623310220353812842354405206547252962098794369285531424343434023067245767946266995251836740989333638674331039259718193563182311443164149148171995571280634268960567617257514604512002788687187830724087813220701682760232319740105651319288489453674136288708269942587474012474074656665396437108050872744846926975693968418673651030761145741819395608125540276249951775832434641266993148198192711684581232422874076119952242168199904638113666443710165427659427158614834610309789849565525484150191881327644960524417398491933630235553476041313156477929219891382167327967456990880115199903596207248873818615889843779469526770174500564278320387911434636796389634761064069751312304308187383448434157624110884180784680078838974095784638474039011337746140100342348405641667892886958527477281589713327271644709163870148094322370296703550526056634037954423322631504728523100227049189133791958858434258339654406147562317716772132980517713952024821427913596340040105028338668427090710458986837275048183742233753430046754191948292627425558552111369004385929551089707463686920546673529675111441237934)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [158197361104602996403881832455363663872,25962752060549764262578405214033922,276876482834883922386098181,696981374102832883206426034821534257518598,28042438110221288937480,1350394638698753890551278301098552587327499,1328622551013761494998710623256511149447184,272040040677724198036314129,373576969978889226459944982,1285060426603059688532028894389884639975447,85080734133492979066594167933251491872,166172729079313701009882182610144008225,291386101679666079012165667,2268172147088005049414071228459,2297859734160186512993977931820,276876482852898333780482093,24339961226686310250395827815454766,2287990063768852693607158782002,301058541308287839143499828,2099772402617957120832509253686,167500902667128020416826783050263828537,85080734143402544010713867017989527614,3050424501049698372593137064001,3050424501049698372587767830596,37193104124837518547021,3763492480381408804661920405582,2278081712621339666353735014479,17525824341162468728607610947967058,222466703393909317098969174,20203587747834056051599560899500119,2416716488878863553430177355865,34241282748907394603099,696975391846130435672271264922239427549277,295010812923025336249751647,3050435381382074904257051629664,2466267935355065087440246282338,2515764992124333304572865615977,1802636566058884298466207144046,2416735833167915194939288623217,64481527938966921497869624522338571712732813491945415402264710,2476167837747515529981718927495,3050406367162404153156858976392,1355848464654430051047491001437534964881545,1355848464654430051047195619345174988789898,1339504275433248199851735054784036905621643,1339509593156626763700139595885861079292044,19554233678300153756698561294375054,2297892374567020304221400701073,2476149696628070683185024571539,2476169039441184532649277724821,18662085000253069805364095414376600,188755243625473333767035448267299756187,2466258269556552562587142396069,165508034338014074766343396832508057769,302267762492004611255802026,1941294314267947965133415946412,301057360662648111432374445,27452033920970023082158,85080490189924980418096507144166086831,1252388663185748384757096466343256909355185,16414045439516299805913073099222574590314289336,3723878398533872664338930374842,1328619227943772032709028363749855564863675,19554610058014967402824729802512572,3179184781248305345582339823806,1355848464654271575379649358963465453770943,1328614575402279006253150736233630898264256,478752777568851908727478466,287758586387072645086877893,3644650234838800546445638768839,20690533973231791058770271480027336,696981374021623979145520266242244528085204,2268149173217337386396398393557,2268149173217337386396398688470,308312391481989175639513303,85080734054245467983759763485796112603,24339961177119318538453712347699420,3723878398533818590357076351198,1208818563975108106430067519261175751776481,924931777783629687219590047155542843048823326352021749,2525699947904559654834551888118,247857539806734889492551931,1862054061462415769924861597950,37192960029470452226304,3050406367162404153155515980033,155537363570656988810633606312436111618,281713661888828962607143174,29518339688731844581639,37635645810052944599304,35421856179289668884745,2387032527107626843687949637900,36750039923142027221264,1802636564730628653166572017937,47815762257045511870738,19960278086147424687361585074346259,459410703171512495842433300,372357417537512892522469653,291385954105702490733386008,272040041236183747312163097,459410703171527889005484316,302264662988605082016061725,264782796915679820830972190,454574999820965605759785247,411053227052551430178740514,2268178192159897108293098445091,1267801730861713414372449491236,169496610751428861677513005044418156837,2486073775323033812326495164710,156867484299486894317168105230293473575,3367343204443599790203704842536,10385831803405642486926064345323817,155537931874327154052427142101500369194,1267792054142494204109090363694,33832327020622881016240913838643503,10385792185693475230774514389129520,10385831800987052239343518724790577,1388518230010332960713868449302452222236978,83086161774936595842370646887915395379,85080734143412215417198796830121138484,169496854308714830139764693340192053557,37045548195469024041271,20203577843105996864890802501654842,211586961295173613380835643,276871612173775768615229757,152215024054979786428379208037089089856,2436534410725430145565474986305,305886274782577209818126661,2505892904176598281485359749447,165507790483617658663402647245735795016,90988870247249385750206958314161521709146143660361,15416364608281867225941056737024337,18986494576495033772728140540090709,308313128414886849001101672,9902565447515928530376790360522188811409234283,284121477454383237738666366,1355827192138223946217201329920690393651606,149552916853314881047665011703625292184,290170534257403017484081563,14767198753991707143278959697533340,35421207768704862427557,155537363630091408585397917617527396775,284125610029513888968284585,1328615239042711351140453911053955111786926,14929656121781454110374215408589232,2079954478262417324638456093105,2525695107773648283055474547122,2525695110135119790055116446131,2505873560772522018545044494773,3050435381382074904257051105718,308308849382854663074552247,3763492480381246611295070230968,2387025266911683102404143880633,165508034357877941549583518699970304442,3050424501787622185336264333756,22433835080338885351870,10705577402895227051768684609425225842033367487,1355837825962190206199009939042497847826880,290175846847588086878771649,291385954105731089848113604,2971186667866800910915966474695,85080734143406172115689785660422920650,227305653569578170133158347,1822452069906255648387078724045,225993748123297664182642430146966755790,11107034378591972055268021117626643245623351761,11106936357996330567418567292854286210001738197,275660766541468859902040534,2981114375553048459934852585943,11374741344232656110176522845299659471373146584,3842681952546502449131768650201,4248764971648702732980424546778,305895130102515090966092252,35049271596843900369657933114120670,279812878904908069673603906664735578591,3763492480381390772662366018016,11107110618461406980922778351016052035765869027,265991427082939928335194598,3723878398533872686337485445608,3644650234838854613822638234090,3109815400085126236027799542251,2466271568626570575566047320556,473917517606792294112369133,9220037974896929349874073808714305998452962096979770481134,990970050079479301606182272353051282119151,3971531678496275753362065070576,4040856328371111521696307943921,3922014084599715015305992018418,3852689442399733719911641061875,3892303523656865888708413037044,4050759841010540090955609020917,3931917597239143584565293095414,32129139384669266393886240686905847,4462944324549100971199264701761799475403679206420846418424,544801047920383957826322752338342437211202019808975353,18243686604871395363286530539244170796186409466,990972708859989429932058085208844562209275,18243686604871395769335699423293316441055631869,544798489266537324369320572927559814167829620784765438,5397335738024768376079648956625356200058493439]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 75071995005718868404093585740762067315202058415292632480422906010175470868520988559986586633173761944342883831696195091149305774743811155052396473408622000502489900786687294676652267106739905484220126589811959498945304614621464412111759124833948390805569043754653302064475896952319122099487775189998555402074814283491139846051958668977447481559920826904906772833473596523419490872338104149903147467513342902725958017862217410951745136163561728805745886460205300090043910557047912143123440720933459032361556174327549719519489833188263462862249285056052417194837949239858244766986173168185091914630628145293448539241264680137207688853822871284904037654265788688981084400324687903523577324025927124799047975304283825511750810256394243507899914131053643769714950851768792515566497486673304046094829521932298535025636576785551331380783442175925068477658987744389538805772311757422791877085879112576762333876612439936606689956914351694221403502906983482469680517042391670187460349650147232184064366186805725499323411645189891371435024235974848889240241767386280646481419104322244812997672186178625489739150327705647538068254511187460302524880969462675195598189720483326472374889969434472183175220328994281265099345657868817864875717770820290490324194002074155540721444818323789013963280465856750414336588735768041168112473799714669514571829483593408334872979531197024855196543860236728153652394763780463991657892270945367106555393285307367086049302972772952145795855563123431474442161589181625225763484541889514809790410013209860155347552372449405090143000873147614584708490727928066353259803941879657052937600744725018014333986106158582976325652344250793602343817837076665810307123515979144972123481128955380861834844050550863973277237616541578161139455775649534440535039791263741244328069017454135931551262150402708839693832850642711128799653071268941265180770287868301481886285423547136314155221577922769246190749083673900063018546806344603972479647007811330475749561185202999717692579669765480916153318290846706585886238358590984930729165370928307515068421150168556714998960269481048570189283485494883693269643136200420025830554661425942873046871038682021390534810070829477427136785690581947638550748883733231240760228768450474345819152074158707112164999737934364956525157469901712444415259629296340291358029702345118067831093737031730341474377501926790030433787095289455201479028195594356663255311817493940985836952781012847174474852574597856192595010511665092041177060167580408323829147039508301390694151538710812106989233292698741647655593926327610363296563337890380061893130960979047270233365476293118337369178996090927517109451494951362785255457842868770385948225725934488730663746922375227957351221484605855537334779725705883817791367139271177970875114018538268520503525190205875718679409097049946457919836812514135777828128216133118625750862320013622697545547746457514794943204752720857441844896529673089893103020978923558966595815812169310690199806211388046074129027169903711572088821889847288303118114059907045443345167538461132488216337128323089501891997276023071468692574207252457500871537871302560904174329346942833327729131682024298731738697875529908180304226796111817690968227193233474264617559008095428995068768993615404237701321031978997931591541963276960798207163591916640239752075640277225848349568691114183611078579887291362215401685648357896742891090082308139735578329681636616783038539005636755547970024978561968376976815066780153739878692877473301189479840839653400910080363298152281751795369732350638917694311266510981438927912777941913760707772489557787631720137234665684743036048772778509138546985461142889835280640451343103542703502989493285932739149688783921434181947565444317649128349980233500459592)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [990972709833663945243910389796644459846145,3922014087108256032145767340546,6302379016024441415971933690426565658850543557980286523907,2297829509096108651813865265670,8118130106725354925127406955185882530178079239,32765309057824266590729,253900693147267739824003594,1355839819641795859770594432198291574430225,305892768649057676887267862,32210268956585868438139043085228579,3549170796561996324,1312287666956180285571575074831736946498085,220050178208687570913270310,31879288760580645820968,296219591114641966700993067,2525669716493504679048043239987,268409573870074366037432884,93181256578523579933865565909221646963705143564854,31436620943808122165816,227301668748563886224874042,1208826539343171935518875293334841816455740,1388499616274617169909220268541880575924805,990958084430933000004920354158941499955785,66504034169966748170186264200674996854046217935434,1822452069758609631605758138955,156867484309427893250410680781767383628,25962752060549764262578406019603021,33059303885337755949648,696981374021653717518250292483452143016530,1034579368331855534931004816516127762618967,20203726354804133578029102169528922,2466234086612545340366073207387,1176142151667820928767489943151653846981213,30830530399284500387288126004828766,10437957562171061601983146912015370733758388832,156199705740590132847743722048825989729,20203617472902108736125902931040868,696981374102832854185859927442764707404391,1252388663348235449807536015279757454940777,1802640193869360825875165813354,4463001200347533046147302429407809510838138524631730166383,3763492480381156550302202993267,224884112257237610619804277,92084595099970207634787649068004009017819082201723,37635303532075701672574,1802651075234881130853891250815,2228560475712671958115046333056,2297829508800906703436299934337,921958352702414641652853530386900663988779416866200196,36750166096499361028741,276877220524476501689408134,19148862829527208778926990093392519,308307963849053923833485960,308310325320560923475384969,305891440447448977056438922,301054999191141112865397387,18661936446234854623263253262441100,1822467788303400159957789874829,10385802025136883935279261779663502,10142205125085246017967721440156303,2227012525008566701502723564333338594581136,1225164083154412862107658979291574107314835,1208809258729971744430760542055930711972500,1355827191975905247057176412669874427075221,26043881727983312981501561618963094,8276074915343750101992632363326103,1355841817297328231272485987768518452124312,112909119652045889599404844442138213253940724832923,2525696318617334709435624004254,2466261898843615305824466573984,11240925980013502703291756360559001673199819430,10437957562171061601981937691192007894748568232,112543744204588244872168101396398259270013742684842,7871441898934947051066241199285938385026479285428491066029,232140618563694054914824878,11107034378591972055268021117698711834777557679,20203577850363389209749064449301168,2416720116099134412842527726257,2268149173217337386396398951093,11463966107086838174090522031710536336195492534,298637885547795384210627256,664559417718400116904120838641510020247820094964177594,2047303561842684755108614097231221586860733,2525669720921750189604904671934,1742405244169540742510531321940816445512385,2060145019782139935793348876994,1267801731894731082500184087237,212694653870100603540992906598626630342,18012661620577288440231805022018247,253902021312841046911720136,5709671415985387303434368606771769558005455564,3109852884902137712962876283597,2179039251643550627919248890574,299841940742071140746959568,79294939099386857873092060593535650813823313189585,168830454864452385740336607405479992019,3723878398533872721526152501973,14766604454508719723234773482740439,286547594045669227934456536,20852545594347693079003287133985499,308310325320560923475483363,169495150051469669395343962523070798573,208704374031399218163584899127166016285,90989450186435845987719400252851952122480102677287,6302343084640866135227850475753404195574962965237999246124,11107110618461406951252111960214208200952191789,11107099725436439614746487136127689676589570867,10884075938569591672701148193480755394150865716,166173459780896683451999504693614680887,88066045449331888568104235682473325087590607919934,2139420334092844190245998304069,2297893584083135722607916260167,1208826541371472343602591231437376753703752,167502768866715606147261295601824963401,33797804220431612353354,162184396292547005003092458127895501643,10214906550055105641757138561948351749762521933,422945295886136763443848643683869918672826948645977720826057399128,422945295886124789724525281420084707507967459576851061389970021235,422945295886124789724525265084537090921200692716542245962570439630,50021635819776617033097211848646573645151317035540495139019737,745382652656300814913727987659979451205933616353450974,6302331112019453093269160746475366886899121989032022023146,232141208859506613449038828,15497622991251338601646828288121837,92815345869614392789193015986718584400389024193519,1383073043468622904102542397448981231377398,90989450219106941139921713008859161571034369039351,1361291651836667374627295466815746541362169,9902565447516902105846016080730133218926992378,34683698350915504446459,11107099729425665065231115085930628228119731197,1263270388335728684155163454773026677791742,1263270388335728684155163400729831149345791]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 89766570488076337746119246811492064155093044093072080927528374542646570364687949763396278945409692100595613363649942080681819761747158218740493262863917323712754738908155168454397026237572398422826487813702255437152240728427927946282842677510518856963629499776915953253872316211180652337780674562535450761752404762676206024179509578449761884360723150791909447183576298023978366460075804038861859896582814464545241362453820864276997348161056440822215238392744941808452113187360387503611025179553265244061579987850169707704236280055495151149746665271128287224370538226964754100088350746135377757495393352220834404273643738673100563045944306858767202030642561451915576100957553728952293829047745134887658248503732377940759935293380355447005657569613560800919025268085216676333238945399806389676905686972831172781726823768430876895590198499975317518423382847277162495632985035662696352818387445229268140571877150790426010534040530831425712664313423183725824735263857180017443498940068462792321814242574196208224458652288158527605328176356574676782738842646051860286398838228113133846349251570795502093822105973040091017342090078209536164333717635553262060129922772019001954273907630719493778180509356221524614555372319921143801772168816604837638830561198640788804854516405406734194836794703654178401566322229089316014594852145588215538855926210762210632978543689792792486795114443964672735486580237054520023244814242355943468599402283535420717451288267701641040074503781951318528851578424651872531707956673479908729226419054963509581916816471369610477783678571365442744423063515582667630643774353673519370552437910760384527923537271260131223932490174224623959874724255443656281067118509864690576372174540206274911251079354355399126368746544232682420985154788757009038225607113711363504810833464720088302850063329339463903387291539561540972524842500070533329889628038497649744903283874362034941252108711197299748592918320115497848665971261763876849408703013726412381411963675887413248029936454147101648248093570065148633057963416613440354378113085064236208574096534327595893965632442810596889233007887776180491823363809973379536498296627096980887744409641988055361421063835315112775892861761962518063854967320738182072043669534517649267177325307064968023426575507498603234838591035871243428982870367847621629313222135838828815701329055319579084302273384228094226125264036901553451780576680560917132712904320817439145702727508488057763470375018523744683191588199229298232440107129126132407705847599322481319816045612398520553306975189050598013023576039164709431801668737596969377757062114844308245557545596887299161827994930041414887790901355518835896820477524467588890249736477912227883929507448827302118377535892317130343365381856287006299763806118765778498614149777255214771388196008985801991034635254295308344567607816087816873186868376497524499675552403317808164709767101971229830216539089211338591348175780177964122560107230780955580879822476371681104239532395571842825501280883420785930654172823348487780640329566328159632456639561568026022864847243913945777524332548122804351858437016750493444056547893259222745168454827098661982943829632917677783108840555909332878373880786344586946990607035588633443823240312311919526699856299883629520385850845998640109448702254780748403076970249109878230882701848281651546510089732891697893260157149961679858731924995170114902681397417758877245283757615570182473308)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1709706232390305588549375612371449725492225,89892967113843396183734525839626803399043122404357,736403186596605101537315623704444768894559542188907526,90989093341833595570523435993649781287095954512903,90989450219102949561275941329747595485970001763345,5885465386505172166768772782547156728309901110042342595609,6253318205167535530119271510226194215672428910383604636703,3437802979713975261654830662086188800694799159806666279664005414296641,898034304638780221797370133065897557430649368427699279,11107034359318003797696044744669168964940274776,90988870247249385750206958314161521713544458607705,46773628212527709188357971511901787840576546806874,1306833179470006963040890632664595327294555,2139382855178826843498389609567,11107083379917422668306472663285433012733025550,68698784565354902939272745015579827634050846301458,763346700789833392720195427015462016892772263749426497,92084595040058576360625357823364403740504841985350,696981373372557189078478699465363457350984,696981373372557189078478573364573890977097,165508033872532901596220378094083677516,1355847133884495709248352194262714831019344,921982837806002863353958835895134887064727369961577809,422943687550270973626646051618450049742201063211933962115336281446,27499792955188708575915603871744548435657612525846813575736831178507197806,28383337886322523281903664580780834653829837575971870644134413559748009370,745385208276924845571796764486723145314493366670138802,28383337886322523404509296353010906697204939346598660303306583518031027642,90986684589101004664257955123956628628072493161928,3167670148282478066723247530778917213032746207523924473704257796200405502192603119344649469854520165325201747227826363868,7945532618810218456798077599922719666716785238152582420115562242129219408642628233664683783383130442911096319]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 752594997686813014897029187421963176730476017732532315238688346236464551908793103423271561091766722419576201345244978808714511408402911654596817709765947649407120109138051365923145153568067496248163722223990435788599556609216491162716612066116785217633049492161959279947196593604865309302514653989275527009393860609611982204026479854835861426482102986279412502184501257192840943594744282248517731713559673741078027928019153573693022231203366620690352038387093903096581184841652331382672838202515796261478574784254385809087704850870114606884356630877192684389010845590979735491682937422468948109380124396184377113409383791417348653835464618068269282641444166187829330125062806146298331748381773539898760034340800721713375320633915749345811264427520850928229785177791636978383937054083800997794752346630105448787733892335961273971883622550507833225991245710778436266873303712600024134665754450016463426615561919752262935116814415911850962633313785136725089500557803426788591761333766004777567613406452238929334904227090467727234970620545349011445928456451797578810524414174630153207339531614506984965494926780718737879335438079432862268138041895246246535006983332726041614609627545005251579440116217379646422727156066372573290567752580075936211530015990929543264043984749385079220305590951857723459690422683444629832719572976579967314054886029477639302275123584466660332858291928522605286396286413405085262070160735797681992954966021390028657122620337304748501541170591454458004886524544305397580339155668707710968795149113186558968972914579856166121256521667043541771938831756763665099137788648491901121011796455626485689409621810887627011646959284947189406658932885773300535458703498013429616019917458700690591542223755294691523874851564425007067712392100065021916426753052465811631119186694324562001274047402926041909247530890822442789422234693310890923571828655387007319896278138334618561224214860173856622715870554574464277079945928800534947211347075592817765807457849832936534834286753893196801418777657668677573283824594334752789806535170574935169863313207710586756164792191053042234784872291924719458019646432659968621867542388188787517583038768337488981065385101933600449785556011455937918190815074577902563946082818893425317253687950821580521274821275828429627944509570672629497143829170923798145527175777564042185809774886628420012493098282731660399538056006406393654543348652700250272381893694056989400112385662780305001967865295626229658127862819976834433698279499380864684536707507972672676298934964166106925820761689096736683003755588750967415010012702664136076942186841426845891218878644554622832275010394624763221386441012635525615216848626180257473517815378904275088706047354366606189377043615851605278743944772942009277906850807530056376514845434937258480573221933443216880585322387906028607999704908567638415414116183804941383422555344055279398600319867513062588737457759139778461829438)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [36158483019121455373915,87700090128064535294755496644262776006095154880132,48213634426400688246244817326873724174475078784720065474469517,270826244305052601908141710,696981373615975810048128034555024592477840,36159672096968040816274,11107099725436683003661732284338326161436909203,2525695110135119783458046680725,93912587309132961017588138003858495418781746798231,2505816732108964670865521417884,1023691662386278851980721004424172527853218,27452034198080778837668,92448364659620072865129011107736411034116637269672,1306838495002627783661404677102453683691180,769311085983241379510274374619068056586566105250045613,12133042793893494673844923473066356216504131246,1328614575402279012297779834240805805694639,232515309951520492881265575903479729347728195524217153449363352361017179283124,28041933645486076698294,14118260696385844297372518647471799,5321393286102179641421543719757803804826488423428805828397,127827554245535389767386425137795889713062840891055481162020247058781486495339356041715512,1904776276950855703775344170103620716649509054643663329342367681140970635851636685,10170315948693623566606733337645420937118261198,6106159707244203089879118099986514310305715010267451695056,28383216546816466416170114246030240398892601992702289239316148757871370193,2525627403647438611418224435154,93912587238314348369050119184616705721865468583891,11463938871864382090616384374707007775431139285,51629113488064279776362590736154652091929911929076924767215577,70273941133790485819652280670193234245874035941021529994227910445580141139016764955922145989119877099,126832725647505360186157416231650378866509942137163484579114096953746137274578986687963135]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 565574667917066658402925955145789812507639480263170102999330761591009975311269224623254995642228973405208095107274435107442450695916219525503780993875134242148163864170098869595545921390573071768626397501244649987106221755362125720878237179574712489034324228208216311825732035162460594360942289429379749129773019917289627643558053771274125228822170423951085946466909037171216680173205927247778009964158114268339498509818935562368510676122513526502063498158214429456488251629186750665632877920642467038778477743062004753849678859846566569892132695445701539956486223129248958303930771159763696672435653188204495671253656529598401072728973721109111968123413603471754510237701173611149473440936805011989425983123430450884486570301572329170824794063120811727028204603911250546139992262801767265637228332631394813932251146036642352261746302731631961263126830940117494825655916387622750526910051739779005559384042246508626531254597942652440068798797122869150067608219611623613170592297247775423058136705042448811364663090988394089123534861942103593833845794907542449852729951277828451318542530385494441090732254804073684321478925524015977324797675549559312250749782695575744543690569873231753246594521641824460550815404644577317671798082086827109370357797107343670141169327400475618828918419377170983802188444480861315315287596639235654873526198190178009929648162962183284667881006912748023314781002182795475739020316660265383303604261937675267988018816740969803355285335379468849600984911485190544872991740397475563900591326342436298277268610407388779952379660645472676826321472983283602874038149729507766714601185435514978927657566088406733189440374221703537627277721132344690239990442100559171454711042967611704664756032552006782602807925264435612756936580548635472970490632903727144437773017132221278359464564731850103196198053018010229623496917762324901916154023126091757596689406350082523768581567929149930562531604436491285577409019731016156556865941949320821738743932090389699382794537717102266399466654820886116825789897785257217472441885816770499588232823142446722429675352448021466116871930008522839737479791014412145220936505034342068615202610301864995812047267503304195685075987398802986766634631928908921323537327930221767999343656235895734644147061316734500274223535352379890944086540690110719207607161764836696058783587450742248818399476727154002767183801751111745155870968831352222713282431876148925417839627982354678225767282432154393375521701477621611788511693761407217352633727101097151451833294393189641336553293697947123834168195350384278151789227413910091533514766183158575018150636749547602767539312939150603846910932100735069197881490866523825798014519501510975105504687089688011493981095651551030791698381353396499545776550659727047473092789474136072611119825765354459222372100788560403132122552674884145271794281603785579005756368757677258529738111157511651353882825855856623847869725)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [422945697694159706127256715365853998036480608054804258908238422154,2139382854588531024339027533964,1241493646080764595533048503130544547864718,28383378341061706897248985917920139334616001876414246380408429143729283232,15300363011576571460661368902756537256801387985786362031446457215843174892513959551152,748378731548112407474945139406019847091469864691966135,2515690028982537375766131188017,11107099725436682983847438101052747555979075891,6253327191578092208843139051260037557660432404233399771476,1355847134452383363856415572455048554946902,28383378341062511543233680031859598448180644578902976001740631946504348017,8296759330105262860721202891303574905881534834,11463955216056524404953447921250917141365694840,4659346230789446663741284276708789004651070143130708418941,28383418785920030277434652027769350251606419776194393786371207437487612380,38633489355135735382490583026406714669114100327872230733219435017547155764343919709563595670210449941524177658343,15603927260781409925327619843272420815237296978958904937666941728560748432975608586751]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 22076130587484995157851790950570531257814666789725201629059797439964355858257139517282754568527712666684174745926733798565525606966792498683887958055391304269220729795120361854516233248956892564217586987315936729163320366456990090987273155933758702941657328894181060699963193647156726819648133294643095706166237364749323958230302328716340341487998004914016757710333813979112185628139549033147561775011477999941061834991078895908314900335322373624920983262954124584277376337904867422397503446551132772902093548507199944245045225906643493597667912860185450345104097504581998436682505376820752641359006976366497403254861200830145348958327081782740545208771537100366544058185044392556018353561018084498549902680069463321786897112888702970943075681113804055678576340162805379685877864194607192897123920627729374683566174134548726484816177493763027463294594698344299612015882698318120894485082471736232803339181378555879979490863401133816763535208775284978071899388027487830835714895993531640673256298762243375220727786323488711483454975204781636046391937518583745648078360236786300479594614394034608392602153548018513416918472606564661293591193611298402376862449805596336233033179164189807137462426922334939208667189053979675277784868952613804085069970006763342754772388422005431214669290497116338087986318646398969041821382315571220968713669349842456404615356737811389983113792178404077747288864506689260591639547470068312877935018036556841105855916697783069026650929580879241893602498996993657634738512471508753462813208483245899138855328057831337327717180137267982443375251003474983972983205433564968910907009791938383307962033578722719796912477624340297366034984724396334588635263136564062883885187874281524469066931310853721190942978179369980426204757350239580143331770092759783834919355985540584237379277443541692342048194880788198627284162119462949330579654404350102564190510597538330369386372972429230707598153774477296382953003561879361716450288900089115711388116872746066076306224355419946989792380231255984421504628810416119207901872331376085445299966762348803745877436469437867851880542282646526688864303673956465066761322771057645887966839063303508295360758074250707102197579723877753344735487684206669394118528130203200609963179789978956512089955657963781162128438665718909587878603592954503965847875270716406730693323972337461015140177530148321862639587411720597465246763103425186502444100432130003935084498369441496691853705873828393836816085982397099984359552576431596328859913039478213629626208766289957843092289060023360373591412824520704975189587147704132559851886617417316737332355091689901348904405699339850434527011575749872203049996331205223839102017142379473780930730571692049879287286471544521850677240155145331882453601316855169445413773311777334663148882709553199614953634195228272954861820644504383232155031686530404976396)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3235509571888129253463284735671981929706863410865894529683157868159568,422945295886124773282185792086312477452887795788046335198084113276,1904778989392222257862884752634801745494024468170480751065775652840594582164382606,20690256603330464529974014958871441,664559417718400116904688765918662706903161573287338946,64285221746384366403648393483746899579549115515658404170736579,10617847534564034356224082840089667346605843635328337224645,127827554267762041821578884074041993388883623616744630793028672623563837337687867801379796,308310177638429583765119959,127827554267762041821578884074644644201326555637479708752101076011458508933048508584731626,422945295665397524911845737455886807198644826184959816006077162483,575680024005321178000708296177098257288067432269399458306158397104197497336330655393341824095246106403835,419650268837839552156687219172880093956389653270881680316954256383]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 16464064684150642227569652994235221933178161445541620640337278173487940988332977799920750870057343267221232211087717528692637995552191965457437985334452478623975960385721852731307815285489340269104019237581528741835371000632404733168758359708677452070040871935520466685245416369612553667475057096850061129320792200259128451645117643318659233798271488376948542267032594951856485886785643083595070792977513383996635979754094498911275103163579692916715892580541511154234029296739794044641177245333926844294568353689543386737020958059178674647498854422819989032579711052609154373709579529134073771611161229177471586326700675260213802226686236410735214410690906812514940918621354476313825090725015530805324405453103407209257582898557790332439224368282448838233075607766745522012378939880319401943427096297186862662729628851162682774352935366131268245995903252901341711310350493685057367652127920863379242908698036161866756686556955238082332747439968740153324396808842529524502104127864535619061766340673682111083524349624960891136985057230723995352151237649224460216686165910463179720254164171718225420053702646534401100061537617487784489015611791108667099700927532271322568085549386367735538516683795807681364099481672613471977089250288318753469029333095943174121624615281868381320639493505669000334725444408385879921156248606820279012154640877678824929907206602443678126321642776415511065512155142845833746125484473774567878982733025851678575255566208402896678731064497679346497486760137216622742322218365285091868769847149342391239468779561539810562668104872721102157877278512742323732156694673787092414748805658334826700778536363003091469923186207870078956009453896846110652566336474996119891799106560262658767644511576656994416980076958426717542761076251525536495643790001975491272686134153821905950227703840122543515748798817692702689298454126436736879993969329869199254569329740228586957338417891996737975389400366466083330752302377742990780946012425338980636001584002078950511617306382323091499269632237499889912737346579764202818527511136730745999796553820306655219020497517722500548670200190352897193690659770091254961947172809207157015013968526129024386826055228931451012503784270658364964663029718778856036783079432214446768394795343505808848954139768778418195950658308444162891833990700187483300255139374382828015351129482787685110226805630853795465995229420492088656070146875066765167348432589549585588573472254258609461456959069104958498143050594962674697459917825121811475390419624208847479939840148072163555039030289354600134562279623987359832692981145998331610162090223869260143952335394919194757469607061440354017546651974790241991428594349882530250485697500096058287113140555114699532004494789372579625245272308981226447183107617683272726590668437925611519218691915919727144021986808073047195736464726232160028663154706785412790466873394120)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1822441189426305164134024750090,93181970294936043341008060450935683013611611104280,1742405244169639823655217615867257934259258,232516966694242068849904329627960568010189496108460418486653340587642133587098,9902565450840621132415622616443195191436453089,718440598938712221355394219542365885470912486720316695,308310472894504720279774489,87700491606809667435414607362714597532420840039727,232516966694242076081321688222647641722888780063167369412070011217849393522028,69429446126588399961401384721967980087733378557293,15603949495576421120738963449485356865970626951562121185698793963144233132569304409550,20447115340175244891023092877501903,169495231408926528963781417668278166994,93181881059278170917709616169837499280475048060374,127827554267769279710606746520327038438888043837348563739723750201829551212627889025885670,422945295665397524911845737455886807198644826184959816006077162983,227992181546633498824107011624965517246409968418715383506408760010037542692346,3437804623410457653659573112721863646214353289328086015660811167147519]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 115335249085241807892366505075766708381609934725988854978354788661534315442326024623352016061327488082171592084953343408807573927550629966193627355727953291263512438136366211471212006673607834245557983973237613722491939868229243388500785425166423601159040490678897487692226586181351991036477081778064369298597586145767349456279638326616083688580527264076301445747459526983616013180308040206405100237254161148536916408855653813866229959125377610932943148582444951505935037898135666661729308465970275375927756904526853117796219915695803635133455226857664151656331878883798865802528933306419156267652477014132323563784136384587092695629787624007824955064181666918646921276766156734965526826862346785237449258867123931119779060992150575987759500783063574896017088902665873807827713526798137316402090672695705381452364496711755494301000269994282735610577297234786640618999664916454214986256925110945552916705470294254349693730177711235058447196184004366290790722493274153508629324660309478485532632477247004035915912955062374590801672559605645177663056129838599541136099659342353385649065331774813626889692744423697045287733760899384062990479870899958711374656379628452887134616152092278312982123494420307116455697941702042395680712128212617333282237198855119479324208956787693044333388314310783513226690708980483158306046065632964568653588151003586082595217587237218817100568663845124810822595497617423754738610835568581910970839777403567174545731970924870360158709988185180667008019652842910291428378877068560396667321677716062287788219131963426556861476220340699515591252279434648462775244657641675278326958111209822350730315022038303835788377617598092892792909558055204676167822821903450194702875429842016823404741663596232657034102975255414520353311491758726647458536756509205594701350454095884109645107066635204381947351189346613109259486563960376958543538891908600242575779360674034690230485262652035292654522277952871403433329344295270028425011677360256562706072874528342451127928848479813235684987110809775487058501121293602361186969690992009715605860152341784351023451426180642901863133894164689357062571773478668624514126090122446557311585760752710839995654790382579915826912932001818192575143432032880212887039140416158137041160944605306659787778018028647173089523499418618024247672554281259063917373608419491353220921913362700512228417165834011935270504536480349179337327078324217452323936474098313825956163243561150828836369094879854415903299159327175240011075791950798695526520744914184000267887861158133741163683600980970194982738483136400271709556472883525120726118316706262604049777976310861459596879507513569549271940198475843699430161257016902933842582437059972866467584092615447017970712590915750305214880235433219164196517561804515628469392092899085492055915795936347456268151855138617996623176712752517367374848208945946232767244492144999398147732416903481624360556564198329152)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2352196562604142760249000951172581199390260,308303683483742931675686500,18823957992635425298685299568191082,1306839158805240154243897916934923524712051,51629064412268278843591096581768202166095510786902427826562732,137389272077335854617954125024042401495030459147954,20690187310120335588412207662835483,422945294488321219658869590465222746120917747767398024614675654476,19554233678300153738670968645363533,422945294488315232616921593580542390904803585416062652014268950351,10385831803403281015463050269534132,1399401283333187910945395615182146833688512,28383418785915007419059832090512136362315859483758093293909724975844468726,295009779797226820886702071,1047163320918631898280336578955500543139861561517100083623489468540088187875754608560455460863]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 15185280205048516784358371134751178245337454650505238425012611244012150747375529597903012123281833206832117107908904358262339012940352554148028952256654435731480468988469637821293356935768341164589447695430877550003491906519466854806141570422802306121331933817338111445170936715049539804442993344143780224575043237610597644770895521218829000271273036895942054654682648157896397397292074051086483222833344481602394703284667230902587278105186087627689171674177213121043338894595574906643283510425561105939269529152302553822566134693127323490219367083692578873070771195573029295308573055024686836564160543922515510226498096826401441160559723505611284705060745708111077552453278723873649751376674436033037195030024004020211664059386118780389586157772340812855606041675033800267060774579722940328425263890622640864229640079905743652288559469680443888062558428453617021219621924453963233341163551449310893459739644454703954713644796964698684630037972369702586065684153241859323120258614456494921770431282279448499273751772420149582858071361489614889692952112815573395276407599427792292827664219518513262106160867106793121850740116710958331765328712438411615651070064715317097423452766768269747199423666197805563474414544731918764613429963117635577317714331716464731233624719509848772189792792384077395346416566886765847968129045914069268236267845669924739080037676077498483931888812818506288149231791849416051866969128291027423280767732318268365001373151286031824908069716970708928426082356670515429857820795548781509472655319820155994394785801267900043781538654163278306940311733440157560693920125077939025145386916439983796060705601456442608510211358869641465331494127209630289096373692353164871799714702086118265528612317108752000474219645115946407779907916498595758555269712176782188068004332860754461841039342946003113397071799233350994555714846347671127092886440550811059378746028176036440075555084418375985379438026620457713811124758462685257140885684511690324034853860792119157228449536770638793296809125557009640035627939953223670206034884210995332026817184739493403256562591591776536254835183043700312734255898840071113140607449033329360515954402612165504759153430114517706715986673203120182741039096827934880529999818679848935284145867020253492463537395067139466599406826609702041288988989251976255686320511182579236851981965885191643422886173364251399988018583466908914272775477657430230364178411503417944992394380140053569844495950991264138176547913678706194608421642009592118161670258352362077153726865012047880049316289935541303589429674103768795974964759458645336022115318376335795286108697496035077256662887202519518979077228578848542463867814088138219812735146593367149068099803656339678591502289748012526357109226600961084236836513027631897987215503683564101292608340107263173919020643311279868908317855620021099474873699358698263167692)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [769311085983241379510274374649291498467830511124785413,15701113137996055842004103185320159365471152390,308313423580819617781557517,276877220794718876200478990,379619974628471217819822351,2047347418577496177410013833326671870896401,29856974723799896996555999982037267,85080734143412216007620714575462934804,2387034944959824519299019254043,36454045257665012640040,295009337021345648611600681,211586961295182409473632554,162184639830051324116146961136242272559,308310915688428879440488775,33832327020622881016240913838123336,14318407026049481629844376046253218470037203274,1361286998889377628683769286687766368430412,212686865038518680231740483573186865485,304684285785520988619188558,37192960029470448068943,494477519654606944696674644,479970409819231394600200533,3931917597239485893327519918425,120966563040885375977163129169792608602,3109777922941762106782305298790,120968835175922738574861149528799848809,14766604454508719723234773482744170,479970410684036886761777516,489641817240953920159426925,493268594771864198888237422,478761484936488648791763311,475134707477644761267644785,3922014085042635057840998754674,66503052779273703265159334077001257946988233173364,14766644073426270429672445659195765,120969565312942190842306503468735179127,117293624564035937951002123124773786396067743181177,14766644087935446876937377002760570,478761485242702632563976571,1682476992190567994108867875155371791001981,14766604454508719723247973260405120,117293624564035938356561177470644715352647137372546,120969971188956338419879359430086044035,990985338067531358754149218295869836765572,120968348308949686298071517441769220485,3109834742898240070094595467658,10385792149422749001145461331372431,25962752060549764190501019967269266,526613085935828875141606865807961157684559390640959720464585861523,245252951054120384636087392799660190101,46493628061101403789645641372412388579497292687732563921704373326770383254,137389272077335854617954125024042401495030459148699,3050356800613450082207563688354,212686865038518680231668419382079170979,14318069404789543365324659080500817084430461348,2179012655275465051884344224166,8118168230980062943416963552396439263241873832,305894244658825940918249897,25962752021863400093065534578928042,120968348110838171220980663948849326508,443702636167664402725284269,270826244899466171747707311,24339961177118580614623372737948080,278084522940498864525486513,278084522940498860767390130,278084522940498868820453811,308310325320554326405622196,276876482852898336198142389,2971207224918288568648252926390,18986603561165494459923175422241208,20528116219524925203885825057302969,66504034169972067840933682631879420424549928053180,85079273245348761317871070309357365693,1904721992009544791796408155417377981663788341435681468889515699937733245986974158,26043228021892487421968038851881424,3763492480381246538725423753681,14929656102436279525083733486217684,990972709346915830154539740645921749903829,1137465538270571853812953298744564748052861312994552280,277154422952948685914143639314405403097,48102868083884900084762344715667691717567756602499254290270179858978301362295480474210949405699680172908045183487]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 213754964524518738814808727041689086698537752268016597684096801172746276424892186236648698247563124318442745020849444203042085213247406940578185665265374016813622643044109353740054487325480126897737972392236399142331537048081785258503576167714267979697079651135443510418519873120614934537016202331493976094389838005075704243221634914975206847256186560264779743583206707797574836024827682401739708713599471671926133591835491649642049132466615556224244483442331376437460317522009181822192345240694165781889874851704674640951708584986896598432479761311233802176166422555618485903600594462361575131610896736556419178551938096562592123175758972016683357648296099770670843899803616867860712892067307396914263677399849773893849009987068712732592225049647580424338435546643391806936044935882089493521587778024755145431384349801069516420759792865360324916802340034128169700434238703745787205958327563181889954075731034418036958606706492179531230511186607079667425084485721838234083965496810212930610962072208689065189994712749761377319975445119014237754758030450600995307143709894991982614172449791279842992261774535952283384054768741922327430176838237552859103186102329505857603666796889120497872980699373698893170216344058729392918549817973888605002974271795429210090698109511988233442953832094964992215312180493611384942990226780091427828603906183040706130385445852393989196598322716842992024611025135381747518214598847454202634866468763875281897866980930366389885140155595967384361410381412202632962823588657369973439871325389914763078064072175811307461221801659742404395472908535078002429947984703508946837658208991015674454069422291294111479577196770512714087728106344642605316613784387020975612554746230298573207100331350006454915374985553556396741390454588088393951772588315766791433076454512629827510883183287740076736374700591523904962753238476023964188883076424118866123790072105685201479724995757622008442570586155335716226483074324636220472121747881279247211386913437556987624785685103385594708594182227895799483971653433777777215784800188063287175206632879240810451565660515323252789552826367177563917415442712441354315958839684284026664918808019743413156447467980433186661484124196501807514251524584809200517296016191810881157621538423372178045147762968889108445291525671133166288034209650508312248878909356102225531258678591376677011780234849085484655342389914030822449167230605434140394496506761235704841450841326008488543672772023316740771770737578516764013402635831855048690655754908365697155570326151540156897355098775375355174929789717520197970865133125989737332441466860768165768456294698930679380303264112727135958211607984092058063052427770551786701855273150005788610852634971931031628183243824210587489264012316260857311505896242971609942130203872599889550177888337893587176284971377546514456034387740877293211275270531388610384522897055946257305405866935546331215657336257282148847984715618263947297417884823807155634730176885352772095732903485127669286898700550866797507381962023229885922731729093971881072337210177862926969882080423351343890615991066103768003192187256322828221943746219320823813413875128381200935577668801248246365690409842342965313409106669971422865191370266774169096032061)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [212686865157380271538707378892490713611,28382569432400834438151242664715319598671620211513934982080558088648960543,2109669875351266758725130201632,33945864616760112261667,2525689066096335495486969784869,51628941668949898772949143048612383962084213666052485422688880,769311085983241379510274374619068056532520708550175345,282920816586825333699455856,3464769509202995847901911358849645245968709724710120409689195355057045,422944290152049544100653884117267994939775542573770004365070052246,28382569432400834438151242664715319598671620261055715955349809201157024679,51628941767727679273677090266788832050093165186793187619285930,8578361952818994402829560639438826484365824906796976454599624234667499292319726085704977529187327]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 14875881886114270516158844161685810519804586080348300767352121035299156804857786614916463856234624821345263373242827044801490346503610005668544621841702400116489882823881903627893218725830268861946750889848079477611969451042050953851230238721864540598522852299779184267003180935159629392618812962981020004966011137492977158063274575816512743297376820744010200770599628441648663794819539155384449536590286992019153890767849699619288817189031993927757838183850926410764253936326199712588560786964130788899377155001879368424478855047735262500752906573799134710330289341966762130237207563933994979763038323131308650515939512842595691198077453686314875179740124948223229842602260173770752175581987344007868873430097335135010063179013430888211081378217381994139575304963433343133439989352549858072472609127266377745923725911998295869591112322164790496121997433355213749678030900471737106020223978316541234498766819079286228934752795541315523662570178095882156976145906577813244995933311555212809019424018525089758608952951248869043641059684276181317512839489972745687938671191587611410264622527399501285883252601512575560556772724810234018415224084721923765054587838314899134891281984115186973256969893223741065477324403563944927613022519790740851655882372225445981921224593538060319860131349866957261559009306586431885040983318283363423366617389698408452636022883177945261185679041646649803655453423931107986716290121303155284741460699535655516021652556413338997405296938402182997552262525423829378593264742317401688293216212423606676198851776114804296337393882978436588062692322861383362692445830750145091065085561435707288764691165451870946213922015457442686501036711332560897133809414229981763752841733535650239913803457162501122487966533148995250487491890831716220010713344632894114153488118411421161850482218297441267342905052624483355900929299539500449178606599409928625608214664673011911916646040473076376318331483782803942756295942970429596130918297946993409660056892995239919580957523525509481463638580767504655569056525541062636866323412753339761502590439679976877512351182131434885332074944463266002134324691485569198982704328342062949488375317894906805667173039608456820233022494897912526033282134335079543703313817197041016674680312710414218162760388934096013333633735471262463234075175828419411816005397677616192472534417337642228532235158476967823109324952839613676092821411872932194132402536518444498789607729232566399327284716221867599176120335267137471625542569152111418194639710370913497148341465191024341856012149037518037389417183463584055378606328765494299534229622860150494722863685675616579416031794305179335642608624891405469554789853962417454765026937808176503264759219969280687659572368544387907449180516234378011928094492319510937979043006086576621425016320204269873860073067252627506684864659089300792635268604127129819485644702619567692603640015064465542761)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [34536232493508948864061,304682366927719370751421503,29856974723799011426673701659520065,8117928630982895777700474756778875099069688909,3109815400085126236027799710803,3644650234838872595242509937749,9318698381381461815921174758304589033394773321151971503213,37635807906652835490927,308310325320554326405721203,301056475002663029939317878,257528060955956384412413059,278084965896543815788604549,9318494846817440565058503511615762338346501804962118970508,2525681805752205270285135588494,85080734004695224972547160525899836566,3050424504739119251528302046360,36560979419966965192648308730072749212191924936267473785498802,37635519740046482910387,76534887368017514156403920343821816822338458097777979415768260,120969971050286500952529507466081676495,696981374021653712682104292167166415252715,19148862829527208778948974688808172,2270484922229949629955079881421266451475712,220050179884031031415352577,282921259470812692266822915,310731571484855546544860420,2453565796405419535847419696657722749314775881725388246388442775039239,169496773020628554313655376248609385739,730413587199132499196298762024607728163421361993886994,990987333207906310672638521394416021450003,252695752238677798342569236,37192905966452840246549,308311357455404760074759447,310731571556913140582788376,310731571052509982317292825,220050622912362286677699866,252695161942867439636917531,2327604145468814806548712467740,310731571556913140582788382,169495718355110817317873502197334617375,169495556076045085347861013592830324000,310730684834052163048779041,1101574351387680699420209963017610974067464682165677484,6302384988815811719570680287723615625201539280427826818481,14318407021396939443589633826994409810714865078,117293624564035939248987200031318214006326193958328,696965421338087839006106409514704732925369,544801047920280493376532111236008819775211005254020548,66504034169934845237864797028904559545702220213701,83766108567184432210234073573246398446416833509271979122634183,25962752021863400093072133259570632,308313424445622903939509705,18662085013552287127023523980848586,117293624395216668730197732378910455716580690931161,19488746187200233448990471263006923713878799661025914195682449634890693017952019688935,35122391416788973183771194140629066132834664991951361275324696913191025426960950180433952566377882041609588759696202826657279]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 7461933914802249770472092122211433656810934697027519600849062146501711332542225950220264673450740880768186590625826182638228766101908086357465045779733857443743246331607084441485087050247720895955927265721571145573893977022437358567181543876799263052514001324579198996551681810288237216096456854243043570737599384509624778286786606962252266241565226193933100401478708543430688211895836257974200810320807798451960415782356893820779812574137878061351604459845981738557218831127648395126065814759924348459592260679159499415197483724998548376833765687568901305207302504002381725528738249689213618854070581322168472406952038516834858902608784514409075414762628657893857463736082069718767735079181090367294989002961321484264410361769544315893992874850469390679152425314436896445405039299392421149073385854996880856090292747590244976076242702306826393635970584105829173912073453503374717078354325420168486023610961244994426184633299280266753206956729937640897876301100190526037596842318220149177601671967199272528346878067257358600084396950070993710203325766062231181064944999342219696677556928867077389865941273373419258376826883791572946866899186952403740142170927121136282177147544515970060240931805397471593559008411710312480188736682529828664877813666040224852849290675280874633681390022223236536711082233110416367156111987952316462646089884913822913112487582498135640952913907975872489567160472605006060986443759708097685153872769551333276122417195558185524691857745856814901414698049811245687763508046217348855039347828926983423650116076489545910361708361415304336053986461394443159696719923922573676719100451805983042481410952168238443048381672276007158018493752559629527624386128345297271228166848122271935859510212404128631902235187046290399184453525696313443282979677978627490158082246062753508542795640861624925498720032027146276591856868150197596420764250946483636653360507713435167205160381234854993128334381857031265201453301516263796110906822373842543065656004965670745691692529642486315886738690224515027707794944045438684654962051992529021022997533107825308035448225295903162307232598587874477105345865095963662855207359062148228630605615089532055488527526570688965776265325458784970951692066346889221332054858363156197145765295050254684829563152497056935104572372835157486843833042084728432012135862355179984056494267984531332217139819290336390412400376098701999091831237869100358124080810264144063350515285286260291527518378829749325320198515140013008223554994142692618559799812030301537031296679460134935033816657663670950044101998774943421917926554606450790308829437818745646937457361318112949488880790156998471189421856741523560062191364485904089297717293810083285412143017963342414799821947971290631843215468087030108377799223540750014119282952645654446824730903853264002939124872620542857407236870738128489867645748189260650088643051444355847606221551842001369042409842814225452910401229715243838148331197824722886037542574177206866430767339066823477386765564430681638176031595663161832958528778785682476991311693143211107456845330711726830734179004958207355119030330937472244899805876)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [51628966188878552627170875450584043225985123810099965235310472,2327190335321896490867799800587842000235097803957032004897604559292223728466177929,3464772800211644611669572438575068091592690874493900686096259150524307,28383418779326561192392695091653415824127007673825227610938469673122148250,232516966640243189288080958190824782431248445647031688369707718136377921253323,3464772800210761864305749135628154085067007381529682636518216877486065,28383068207870628687777235096172639931885273902171964883442802857799495678,310731571052509985538519039]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 387798907917338516585333809413585414254137286910408900835180730109547119141151508628494566890965136990421248447322945373991002189832498184744995230148238477344924872914395307404374695585158545064918465386556088361968673658100436405869919297988168379050313251980605516260723147197798665859217633850346006695425396012288352682693962290478834294043950864295171714849976074919464428314403363783788877158316563450658797134426853553373371943847694586164165892223248056585564448878449658143937577246993533136959818215966785189463741056670422132872964168023190176095558904302571007752151375429414075050755255018977455777452907454935714766182011991713223163555483334932631836941537672940629228919544610666745966558935347109711569925443719749284494804241809801804872338513844010140298515196604145669045377865135345919718866887391875790707104631162859917720429082433104412758630845909172829405194370462749988283846221245909443971740942067863633655252829339584954284325749299978309276760246074367067601199329826449204078184429178497949676083960086072777264069922643860926205727396499370688501678862443220238201722971419907860267347547853611489158886126946334632132865813570247873449144695346657066102627289482107059547111627152011701365626677478426897945125311406087128892069503213398226486419040156318412498466384016020855137309903929444249728599202720947962909328447182316382449986915159559080002356631605697466104729082828198975577029522678292750039662768143074384964843098606286396590556024437830562917122991954520231367897153039480582128542846005396214831219811678692594656149803766926448952379079442195239233755461610937841467449041757480883504246649464093382516734665218801320980673785575143413994534999859670836788329938315541507433611825033944683807936427852598093009878582908819348129441369745892602738303034400015771182227322789083243827039639591757349085384195748686800743118606642687936304681582234591534646918399208852892134051269834764536279899961688590126492102049869689512066400362211464996631689536342560251363513651550821948287953886638712386640163336734162566496723705042831742758506289719748586350183949689215605518921077420101574775067689550392483502432774536425338459466728789418510402830902880102368122472633013979103915309624624832562241828015885708305380595567047347522055521545406035871887646651478407873970181742765932147354793077965467962972466287825991486672674472463257693234200938394659197770910820161557310072313061131568160960065903058277266110334101226112976215324445099551296919495564424233515240956476429071553657831988215169452032095862348024825694810947928055417271202905963372473365524011369204277871353953806368692677596106061608231324961873358743642493452852346859821589749397328238084342767937561406739626075524106921246946399522598568064651001639041234316271577285136620499254)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [93910044675688644959730447770717926266974810419526]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 327 s16 12288 (Replay.Compact.unpack 327 12288 842304289867311330370036359316323834195467644985114702221967434604630998765447133992494804591539808363031614347518398853025467922286190496267036490022853019391327652343545132541801855326952129139397190981444851439307236697407150276876900399307209488055081811757336189720531845710745622616162086163188571587858458866326158780387221969972566359107697703527064880329243041202868082717834546339728575519379871348319661312035829619311075129742526427703286861344784429467428328932492954987356394248272887080550474962810916330974222643328377868303298529594798410742993653068519727018296061106719620300079495669087207697632389571742976083063532211758709782779681065773398799716464281021063707155566075296264829262136159249302736748084992986789362383853198804162415951611372248790841470097951449757675999116204457427129444379867725376246738539176870856961690501420617212550001147567497673193442490550452498739669636393809134193127338079625400931779620453630346514029441892908820913284156043139869868859286806279074992313858442410150471449876126314722468744138252242088558044740774285644998426959657536751539251638760158358506531680383074016858643998623849309932153344662292176317524396021594630631137398709466316081031329245921692594939054337114853750582871957626380446390740455092983228997741013984983099491166307018569372777044082816162172903824666568792600817694527686864531524396595453251696594402657229681446020410919003760241820365860643365285762321202686477545650084743453118690920355293942842688519529285044349097617452929340974524942278905124569626189482155960758873792395812753651579015040224203977010931367764805746423429348942521141096161595965788281050731081232420782055294935777386575584346485838898930136066030738235472761345635747102992209848896071030385014236968)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178474632390853426734978938351933181560433337814075091303914367023579136 := by
  have h := step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))) 12614
  rw [show get s17 12614 = 231584178474632390853426734978938351933181560433337814075091303914367023579136 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have bit1 : assign z 128 = true := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h1.mpr trivial)
  have bit2 : assign z 90 = false := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 20 = false := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 84 = true := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 64 = false := by
    have eq : assign z 64 = true ↔ Seen z 63 0 := cell (x:=63) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 22 = true := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 63 = false := by
    have eq : assign z 63 = true ↔ Seen z 62 0 := cell (x:=62) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 27 = false := by
    have eq : assign z 27 = true ↔ Seen z 26 0 := cell (x:=26) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178474632390853426734978938351933181560433337814075091303914367023579136 : Nat).testBit i → i=40 ∨ i=45 ∨ i=53 ∨ i=54 ∨ i=126 ∨ i=128 ∨ i=157 ∨ i=169 ∨ i=180 ∨ i=182 ∨ i=192 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178474632390853426734978938351933181560433337814075091303914367023579136 : Nat) < 2^k := lt_of_lt_of_le (show (231584178474632390853426734978938351933181560433337814075091303914367023579136 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178474632390853426734978938351933181560433337814075091303914367023579136 : Nat).testBit i.val → i.val=40 ∨ i.val=45 ∨ i.val=53 ∨ i.val=54 ∨ i.val=126 ∨ i.val=128 ∨ i.val=157 ∨ i.val=169 ∨ i.val=180 ∨ i.val=182 ∨ i.val=192 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
