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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (.fork (leaf 9866109059) (leaf 10939850883))))) (.fork (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))) (.fork (.fork (leaf 1089541) (leaf 11545744547843)) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379)))))) (.fork (.fork (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))))) (.fork (.fork (.fork (leaf 108312969388163) (leaf 7231862348606289805445)) (.fork (leaf 1105927) (leaf 39033266823171))) (.fork (.fork (leaf 39033669476355) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 109410601984131) (leaf 109411004637315)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (leaf 79791760605864921497911300))) (.fork (.fork (leaf 79791760605869319544422404) (leaf 84122371432581)) (.fork (leaf 92918464454789) (.fork (leaf 92919001325701) (leaf 92919001391241))))) (.fork (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (leaf 41232558546947))) (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 41234571812867) (.fork (leaf 111609893707907) (leaf 111610027925635)))))) (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (leaf 24740957921293))) (.fork (.fork (leaf 42334217707533) (leaf 42334217805837)) (.fork (leaf 81000833945388945089052676) (.fork (leaf 86321394720901) (leaf 95117487743109))))) (.fork (.fork (.fork (leaf 112709673787525) (leaf 95118293082253)) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 112710479093893)))) (.fork (.fork (leaf 7527046280383705464964) (leaf 1171471)) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 96217938927759) (leaf 7600770206283894702214)) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582))) (.fork (.fork (leaf 1187857) (leaf 44532435656717)) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))))) (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 114910844559503)) (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080))) (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (.fork (leaf 1204243) (leaf 12645793161219)))))) (.fork (.fork (.fork (.fork (leaf 14844816416771) (leaf 45631544647683)) (.fork (leaf 83023128322179) (leaf 85222151577731))) (.fork (.fork (leaf 116008477155459) (leaf 116008611373187)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 7748434236364146507923))))) (.fork (.fork (.fork (leaf 1220629) (leaf 29138736029715)) (.fork (leaf 29139004465171) (leaf 46732801122323))) (.fork (.fork (leaf 29139004497941) (leaf 29138736029701)) (.fork (leaf 46732801155093) (.fork (leaf 29139004465157) (leaf 46732801187861)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 46732801122309) (leaf 83418980732527781374738436)) (.fork (leaf 86321931657363) (leaf 117108257235091))) (.fork (.fork (leaf 117108525670547) (leaf 86321931657349)) (.fork (leaf 117108525703317) (.fork (leaf 117108257235077) (leaf 117108525670533))))) (.fork (.fork (.fork (leaf 1237015) (leaf 84023517546408279781031942)) (.fork (leaf 87421443301523) (leaf 118207768879251))) (.fork (.fork (leaf 118208171548823) (leaf 118208171532435)) (.fork (leaf 7896026202252887867526) (.fork (leaf 7896026205551422750854) (leaf 1253401)))))) (.fork (.fork (.fork (.fork (leaf 31338296188949) (leaf 48930482233365)) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772))) (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 84122774184073) (.fork (leaf 101715094462613) (leaf 119307280507029))))) (.fork (.fork (.fork (leaf 119307280507017) (leaf 88520954912905)) (.fork (leaf 119309428007061) (.fork (leaf 119307817394313) (leaf 6789122479188201341064)))) (.fork (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596)) (.fork (leaf 7969822186296669536392) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1269787) (leaf 17044376608787)) (.fork (leaf 32437673631771) (leaf 50029859676187))) (.fork (.fork (leaf 50031738724379) (leaf 32437673615379)) (.fork (leaf 50031738740763) (.fork (leaf 85231410240267290920763402) (leaf 85232590831888008332066826))))) (.fork (.fork (.fork (leaf 85232590957988797898440714) (leaf 87421711769747)) (.fork (leaf 102815008792731) (leaf 120407194837147))) (.fork (.fork (leaf 102814874558611) (leaf 120407060603027)) (.fork (leaf 120409073885339) (.fork (leaf 102815008776339) (leaf 120407194820755)))))) (.fork (.fork (.fork (.fork (leaf 120409073901723) (leaf 120409073868947)) (.fork (leaf 1286173) (leaf 15944730714125))) (.fork (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084)) (.fork (leaf 85837127663781805736280076) (.fork (leaf 86322065875085) (leaf 121506572230805))))) (.fork (.fork (.fork (leaf 103914386186381) (leaf 121508719763613)) (.fork (leaf 103914386137229) (leaf 121508719730837))) (.fork (.fork (leaf 121508719730829) (leaf 6936696433977169445004)) (.fork (leaf 8117288054694580748428) (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572)) (.fork (leaf 1302559) (leaf 34636831121435))) (.fork (.fork (leaf 52229017165851) (leaf 86440483642843358226989070)) (.fork (leaf 86441664369572614550798358) (.fork (leaf 122606352326811) (leaf 105014166282391))))) (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 122606218076311) (leaf 122606218043535))) (.fork (.fork (leaf 122608365592727) (leaf 7010483411371519295630)) (.fork (leaf 8191075032088930599054) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)))))) (.fork (.fork (.fork (.fork (leaf 8191210140627843072142) (leaf 1318945)) (.fork (leaf 35736342749213) (leaf 53328528793629))) (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 53330676293663) (.fork (leaf 35736342732825) (leaf 35736342732817))))) (.fork (.fork (.fork (leaf 53330676293661) (leaf 35736342700049)) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 87046200935750735069642768)))) (.fork (.fork (leaf 88521357631641) (leaf 88521357631633)) (.fork (leaf 123705863954589) (.fork (leaf 88521357598865) (leaf 123705863954585)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123705863954577) (leaf 88521223381137)) (.fork (leaf 123705863938201) (leaf 123705863938193))) (.fork (.fork (leaf 123705863905425) (leaf 1335331)) (.fork (leaf 23641983311875) (.fork (leaf 91820295217283) (leaf 94019318472835))))) (.fork (.fork (.fork (leaf 98417364983939) (leaf 124805644050563)) (.fork (leaf 94019452690563) (leaf 124805778268291))) (.fork (.fork (leaf 124806046703747) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (.fork (leaf 29140078338083) (leaf 55528894275619)))))) (.fork (.fork (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 55528894275589) (leaf 125905424130211))) (.fork (.fork (leaf 125905424130181) (leaf 8412526040113556504708)) (.fork (leaf 1368103) (.fork (leaf 96218610196643) (leaf 127004935774371))))) (.fork (.fork (.fork (leaf 127005338443943) (leaf 8486322024707295297670)) (.fork (leaf 97318121824421) (leaf 97318121824393))) (.fork (.fork (leaf 128105521160359) (leaf 128104447402121)) (.fork (leaf 101716705222821) (.fork (leaf 97318121808009) (leaf 128104984289445)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 101716168319113) (leaf 128105521160357)) (.fork (leaf 128104447385737) (leaf 128105521225897))) (.fork (.fork (leaf 128104984289417) (leaf 128105521160329)) (.fork (leaf 6789194545579406164104) (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240))))) (.fork (.fork (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)) (.fork (leaf 8560118009301034107016) (leaf 1400875))) (.fork (.fork (leaf 25841543503907) (leaf 32438747504683)) (.fork (leaf 58827026571307) (.fork (leaf 32438613270563) (leaf 58827831877675)))))) (.fork (.fork (.fork (.fork (leaf 32438747488291) (leaf 90068884532267569981440010)) (.fork (leaf 96218878664867) (leaf 102816082665643))) (.fork (.fork (leaf 129204361732267) (leaf 102816082649251)) (.fork (leaf 129204361715875) (.fork (leaf 129205167055019) (leaf 129205167022243))))) (.fork (.fork (.fork (leaf 6862972516324592599178) (leaf 8633859947400709554314)) (.fork (leaf 8633913990596238000266) (.fork (leaf 1417261) (leaf 26941055131685)))) (.fork (.fork (leaf 59926672416811) (leaf 24741897609229)) (.fork (leaf 59926403964965) (.fork (leaf 59926403964941) (leaf 33538393350181)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 59926672416805) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596))) (.fork (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)) (.fork (leaf 130303739125901) (.fork (leaf 130303739076749) (leaf 1433647))))) (.fork (.fork (.fork (leaf 61026184060971) (leaf 91277957943850287122169894)) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (.fork (leaf 97318524510375) (leaf 97318524510351)) (.fork (leaf 131403519221931) (.fork (leaf 105015240155303) (leaf 97318524477583)))))) (.fork (.fork (.fork (.fork (leaf 131403519221927) (leaf 131404458762415)) (.fork (leaf 105015105904807) (leaf 96218744414351))) (.fork (.fork (leaf 131403384971407) (leaf 7010555477762724118670)) (.fork (leaf 8781505959783715651750) (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726))))) (.fork (.fork (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)) (.fork (leaf 1450033) (leaf 35737416622125))) (.fork (.fork (leaf 62125695688749) (leaf 35737416622097)) (.fork (leaf 62126769446959) (.fork (leaf 62125695688721) (leaf 35737416605713)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 62126769446929) (leaf 97318524526737))) (.fork (.fork (leaf 97318524493969) (leaf 132503030849705)) (.fork (leaf 132503030849681) (.fork (leaf 97318390276241) (leaf 132503030800529))))) (.fork (.fork (.fork (leaf 8855301943827497320592) (leaf 1466419)) (.fork (leaf 63225878454323) (leaf 63225475784739))) (.fork (.fork (leaf 63225475784723) (leaf 63225878437923)) (.fork (leaf 63225878437907) (.fork (leaf 133603213598883) (leaf 133603213598867)))))) (.fork (.fork (.fork (.fork (leaf 6863008549520194945170) (leaf 29140480991253)) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568025196665124454420)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 1515577) (leaf 35737953542169))))) (.fork (.fork (.fork (leaf 66524816023605) (leaf 66524279119897)) (.fork (leaf 66524816023577) (.fork (leaf 136901614182553) (leaf 9150449853405433594008)))) (.fork (.fork (leaf 1531963) (leaf 94902964506261946789871642)) (.fork (leaf 94905178124558541550665770) (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 105016045559987) (leaf 138001528627387)) (.fork (leaf 105015911276699) (leaf 7010609527555859234970))) (.fork (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)) (.fork (leaf 9224218816401005428890) (.fork (leaf 9224227823600260169882) (leaf 1548349))))) (.fork (.fork (.fork (leaf 35738222026805) (leaf 35738222026797)) (.fork (leaf 35738222026781) (leaf 68723839311931))) (.fork (.fork (leaf 33539064504365) (leaf 33539064504349)) (.fork (leaf 68723570860085) (.fork (leaf 33539064438813) (leaf 68723570860077)))))) (.fork (.fork (.fork (.fork (leaf 35738221977645) (leaf 68723839311925)) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (.fork (leaf 33538661785629) (leaf 68723570810925)) (.fork (leaf 68723570745373) (.fork (leaf 103916399599773) (leaf 139100906021021))))) (.fork (.fork (.fork (leaf 9298023808194401697964) (leaf 1564735)) (.fork (leaf 35738356244527) (leaf 35738356244511))) (.fork (.fork (leaf 69823350956091) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 34638576082975) (leaf 69823216705583)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69823216705567) (leaf 105015911243935)) (.fork (leaf 140200551866527) (leaf 140200551768223))) (.fork (.fork (leaf 9371810785588751548590) (leaf 35737953509409)) (.fork (leaf 96718788228421268288241712) (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160))))) (.fork (.fork (.fork (leaf 96718788228420168508112928) (leaf 1613893)) (.fork (leaf 55531042054213) (leaf 55531042086981))) (.fork (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380)) (.fork (leaf 97926681115941660810297348) (.fork (leaf 117111747322053) (leaf 125907840344261)))))) (.fork (.fork (.fork (.fork (leaf 125908377215173) (leaf 125907571875973)) (.fork (leaf 125908377247941) (leaf 117111747289221))) (.fork (.fork (leaf 125907840311429) (leaf 125908377182341)) (.fork (leaf 8412670172896167502018) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268))))) (.fork (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 5839069255) (.fork (leaf 6912811079) (leaf 6912925767)))) (.fork (.fork (leaf 807167736395659413314345648134) (leaf 14430052551)) (.fork (leaf 15503794375) (.fork (leaf 15503909063) (leaf 14430036103)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 1646665) (leaf 44535120453701))) (.fork (.fork (leaf 48933166964805) (leaf 57729259987013)) (.fork (leaf 40136939708425) (.fork (leaf 48933703852103) (leaf 57729796874311))))) (.fork (.fork (.fork (leaf 44535120453641) (leaf 57730333745223)) (.fork (leaf 114912455614661) (leaf 119310502125765))) (.fork (.fork (leaf 128106595147973) (leaf 110514274869385)) (.fork (leaf 128107132035271) (.fork (leaf 128107668906183) (leaf 128106595147913)))))) (.fork (.fork (.fork (.fork (leaf 8560262142083443753096) (leaf 74)) (.fork (leaf 202) (leaf 6107537483))) (.fork (.fork (leaf 7181279307) (leaf 6107553867)) (.fork (leaf 817072465783336024931681452042) (.fork (leaf 14698520779) (leaf 15772262603))))) (.fork (.fork (.fork (leaf 13758980235) (leaf 15772377291)) (.fork (leaf 14698504331) (leaf 15772246155))) (.fork (.fork (leaf 70730204155725631133859978) (leaf 1679437)) (.fork (leaf 44535388921925) (.fork (leaf 51132727140427) (leaf 59928820162635)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 44535388921869) (leaf 51132458688581)) (.fork (leaf 42336231399437) (leaf 59929625469003))) (.fork (.fork (leaf 51132458688525) (leaf 59928551710733)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 114912724082885) (leaf 121510062301387))))) (.fork (.fork (.fork (leaf 114912724082829) (leaf 121509793849541)) (.fork (leaf 130305886871749) (leaf 112713566560397))) (.fork (.fork (leaf 130306960629963) (leaf 121509793849485)) (.fork (leaf 130305886871693) (.fork (leaf 8707854109071898083468) (leaf 44535523139655)))))) (.fork (.fork (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (leaf 62128917192781))) (.fork (.fork (leaf 62128917192777) (leaf 62127843385361)) (.fork (leaf 62128917192721) (.fork (leaf 101553310987325458780586000) (leaf 101553901283135817486237712))))) (.fork (.fork (.fork (leaf 123709085556937) (leaf 132506252353741)) (.fork (leaf 123709085556881) (.fork (leaf 132505178579089) (leaf 132506252353737)))) (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 63228026200147) (leaf 102157552558725185994768402)) (.fork (leaf 133605092925651) (leaf 133605361361107))) (.fork (.fork (leaf 133604958691475) (leaf 133605361377491)) (.fork (leaf 133605092909203) (.fork (leaf 133605361344659) (leaf 8043744303020015894674))))) (.fork (.fork (.fork (leaf 1744981) (leaf 51133264076821)) (.fork (leaf 48933972254741) (leaf 102762974726248130400632900))) (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726246480931749908) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)))))) (.fork (.fork (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348))) (.fork (.fork (leaf 52232775721031) (leaf 48934106488855)) (.fork (leaf 119311441748167) (.fork (leaf 122610110881991) (leaf 135804250415303))))) (.fork (.fork (.fork (leaf 119311441649815) (leaf 122609976631495)) (.fork (leaf 118211661586583) (leaf 135804653068487))) (.fork (.fork (leaf 122609976533143) (leaf 135804116066455)) (.fork (leaf 9076798002144061571222) (.fork (leaf 1777753) (leaf 53332287348821)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 66526963769431) (leaf 53332287348761))) (.fork (.fork (leaf 66526426882073) (leaf 53332287332425)) (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526426865737))))) (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 53332287234073) (leaf 66526963769369))) (.fork (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)) (.fork (leaf 103972048137830297584074776) (.fork (leaf 123709622509781) (leaf 136903762043093)))))) (.fork (.fork (.fork (.fork (leaf 119311441764505) (leaf 123709622509721)) (.fork (leaf 136903762043033) (leaf 123709622493385))) (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649))))) (.fork (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (.fork (leaf 9150593986187843240136) (leaf 1794139)))) (.fork (.fork (leaf 52233044189259) (leaf 51133398212635)) (.fork (leaf 52232909905995) (.fork (leaf 52232909840411) (leaf 50033349713947)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 67626072629275) (leaf 122610379350219)) (.fork (leaf 121510733439179) (leaf 122610245066955))) (.fork (.fork (leaf 122610245001371) (leaf 9224371956933029675162)) (.fork (leaf 1810525) (.fork (leaf 53332555817045) (leaf 68725987057755))))) (.fork (.fork (.fork (leaf 68725718605909) (leaf 68725718605853)) (.fork (leaf 53332555767885) (leaf 68725987057749))) (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 68725718556749)))))) (.fork (.fork (.fork (.fork (leaf 68725718491165) (leaf 105180088500219139439820828)) (.fork (leaf 105181121517887267174711324) (leaf 123709890978005))) (.fork (.fork (leaf 139103322218715) (leaf 123709890977949)) (.fork (leaf 139103053766869) (.fork (leaf 121510733455517) (leaf 139103053766813))))) (.fork (.fork (.fork (leaf 123709890928845) (leaf 123709890928797)) (.fork (leaf 123709890863261) (leaf 139103322218653))) (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 139103053717661) (.fork (leaf 139103053652125) (leaf 9298167940976811344076)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 69825498701915)) (.fork (leaf 69825498701911) (leaf 69825498701855))) (.fork (.fork (leaf 69825364451359) (leaf 69825364418591)) (.fork (leaf 105784551419033653416149022) (.fork (leaf 123710025195735) (leaf 123710025195679))))) (.fork (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862815) (leaf 140202699612319))) (.fork (.fork (leaf 140202699579551) (leaf 9371954918371161194702)) (.fork (leaf 9371954918371161129118) (.fork (leaf 9371954918370892693662) (leaf 1843297)))))) (.fork (.fork (.fork (.fork (leaf 53332690051161) (leaf 53332690051105)) (.fork (leaf 53332690018385) (leaf 53332690018337))) (.fork (.fork (leaf 53332689952801) (leaf 53332555800657)) (.fork (leaf 53332555800609) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184))))) (.fork (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (.fork (leaf 141302345490649) (leaf 141302345490641)))) (.fork (.fork (leaf 141302345474265) (leaf 141302345474257)) (.fork (leaf 141302345441489) (.fork (leaf 141302345441441) (leaf 8302034753247350751392)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1859683) (leaf 63229100073059)) (.fork (leaf 106993846205060452603936802) (leaf 133606166798563))) (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 133606435250403) (.fork (leaf 133606166782115) (leaf 133606435217571))))) (.fork (.fork (.fork (leaf 1876069) (leaf 107598678076773038304280612)) (.fork (leaf 107598678076771388835266596) (leaf 130307497681093))) (.fork (.fork (leaf 130307766132933) (leaf 130307497435301)) (.fork (leaf 9003074085041039229124) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)))))) (.fork (.fork (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (leaf 1892455))) (.fork (.fork (leaf 57731273482311) (leaf 61029942616135)) (.fork (leaf 65428391780423) (.fork (leaf 128108608643271) (leaf 131407277777095))))) (.fork (.fork (.fork (leaf 135805324288199) (leaf 128108608413863)) (.fork (leaf 131407143526599) (leaf 127008828350631))) (.fork (.fork (leaf 135805726941383) (leaf 131407143297191)) (.fork (leaf 135805189808295) (.fork (leaf 9076870068535266394278) (leaf 1908841)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66527500755045) (leaf 66528037642343)) (.fork (leaf 66528037642341) (leaf 62129454227529))) (.fork (.fork (leaf 66527500738633) (leaf 66528037642313)) (.fork (leaf 108807456308923179341512744) (.fork (leaf 108807751456828358694338600) (leaf 108807751488355205487591464))))) (.fork (.fork (.fork (leaf 132506789404901) (leaf 136904835916005)) (.fork (leaf 128108608659625) (leaf 136905372803303))) (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457)))))) (.fork (.fork (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (leaf 136905372803273))) (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (.fork (leaf 9150666052579048063176) (leaf 1925227))))) (.fork (.fork (.fork (leaf 61030211084363) (leaf 61030076604459)) (.fork (leaf 109412288176133265261609002) (.fork (leaf 131407546245323) (leaf 130307900137643)))) (.fork (.fork (leaf 131407411765419) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (.fork (leaf 68727060930667) (leaf 62129722712109)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68726792478821) (leaf 68726792478765)) (.fork (leaf 68727060930661) (leaf 62129722662957))) (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 68726792429645) (leaf 68726792429613))))) (.fork (.fork (.fork (leaf 68726792233005) (leaf 132507057873125)) (.fork (leaf 139104396091627) (leaf 139104127639781))) (.fork (.fork (leaf 139104127639725) (leaf 139104396091621)) (.fork (leaf 132507057823949) (.fork (leaf 139104396091597) (leaf 139104127590605)))))) (.fork (.fork (.fork (.fork (leaf 9298240007368016167084) (leaf 8855504637150434525356)) (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140))) (.fork (.fork (leaf 9298240007367613317292) (leaf 1957999)) (.fork (leaf 69826572574827) (.fork (leaf 62129856929839) (leaf 69826572574823))))) (.fork (.fork (.fork (leaf 69826572574767) (leaf 69826438324327)) (.fork (leaf 69826438324271) (leaf 69826438291503))) (.fork (.fork (leaf 110620845065368920025317422) (leaf 132507192090855)) (.fork (leaf 132507192090799) (.fork (leaf 140203907735783) (leaf 132507192058031)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140203907735727) (leaf 140203773485287)) (.fork (leaf 131407411994799) (leaf 140203773485231))) (.fork (.fork (leaf 140203773452463) (leaf 9372026984762366017742)) (.fork (leaf 8855513644349823500462) (.fork (leaf 9372026984762365821102) (leaf 1974385))))) (.fork (.fork (.fork (leaf 62129856946281) (leaf 62129856946225)) (.fork (leaf 62129856913489) (leaf 62129856913457))) (.fork (.fork (leaf 62129722695729) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279994892218925104) (leaf 141303419363565)))))) (.fork (.fork (.fork (.fork (leaf 141303419363537) (leaf 141303419363505)) (.fork (leaf 141303419347177) (leaf 141303419347153))) (.fork (.fork (leaf 141303419347121) (leaf 141303419314385)) (.fork (leaf 141303419117745) (.fork (leaf 8892402629997261095088) (leaf 114))))) (.fork (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (.fork (leaf 7852679219) (leaf 8255365235)))) (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 7986896947) (.fork (leaf 8255332451) (leaf 8255332435)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8255332403) (leaf 7718330451)) (.fork (leaf 7718330419) (leaf 7718199347))) (.fork (.fork (leaf 916112505662633731795905560626) (leaf 16577896691)) (.fork (leaf 16846332147) (.fork (leaf 16443662563) (leaf 16443662547))))) (.fork (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (leaf 16577880275))) (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (.fork (leaf 16846315699) (leaf 16309313747)))))) (.fork (.fork (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (leaf 2007157))) (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727329415269))))) (.fork (.fork (.fork (leaf 68727329415253) (leaf 68727329415221)) (.fork (leaf 64329148571733) (leaf 64329148571701))) (.fork (.fork (leaf 64329148440629) (leaf 139104933028083)) (.fork (leaf 136905641320677) (.fork (leaf 136905641320661) (leaf 139104664576229)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139104664576213) (leaf 134706483732693)) (.fork (leaf 2023543) (leaf 69827109511283))) (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 69826975260775) (.fork (leaf 69826975260759) (leaf 140204444672243))))) (.fork (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 140204310421735) (leaf 140204310421719))) (.fork (.fork (leaf 9372063017957162926262) (leaf 2039929)) (.fork (leaf 66528440295513) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (leaf 141303956300009))) (.fork (.fork (leaf 141303956299993) (leaf 141303956283625)) (.fork (leaf 141303956283609) (.fork (leaf 141303956185305) (leaf 9187586568371679461560))))) (.fork (.fork (.fork (leaf 2056315) (leaf 69827377979507)) (.fork (leaf 68727732068459) (.fork (leaf 68727732068443) (leaf 68727732068411)))) (.fork (.fork (leaf 69827243696235) (leaf 69827243696219)) (.fork (leaf 69827243696187) (.fork (leaf 67627683504187) (leaf 67627683373115)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139105067229419) (leaf 139105067229403)) (.fork (leaf 139105067229371) (leaf 140204578857195))) (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 138005018665147) (.fork (leaf 138005018534075) (leaf 2072701))))) (.fork (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 139105067049149)) (.fork (leaf 141304224653533) (.fork (leaf 141304224653501) (leaf 141304224522429)))))) (.fork (.fork (.fork (.fork (leaf 139104664395965) (leaf 139104127525053)) (.fork (leaf 9335178535360133824700) (leaf 2089087))) (.fork (.fork (leaf 69827243532351) (leaf 69826438225983)) (.fork (leaf 115457138711704186634747998) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894))))) (.fork (.fork (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)) (.fork (leaf 141304358985967) (leaf 141304358985951))) (.fork (.fork (leaf 141304358985919) (leaf 141304358887647)) (.fork (leaf 141304358887615) (.fork (leaf 141304358756543) (leaf 9408965512754617893054)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141304359002361) (leaf 141304359002353)) (.fork (leaf 141304359002337) (leaf 141304358969585))) (.fork (.fork (leaf 141304358969569) (leaf 141304358904033)) (.fork (leaf 141304224751857) (.fork (leaf 141304224751841) (leaf 141304224686305))))) (.fork (.fork (.fork (leaf 141303956250849) (leaf 9482770506747171700928)) (.fork (leaf 9482770506747171569856) (leaf 9482770506746634698944))) (.fork (.fork (leaf 9482770504547611443392) (leaf 9482761497348356702400)) (.fork (leaf 3162371) (.fork (leaf 3187075) (leaf 3195139)))))) (.fork (.fork (.fork (.fork (leaf 3219847) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3260675))) (.fork (.fork (leaf 3285391) (leaf 3293443)) (.fork (leaf 3326211) (.fork (leaf 3350935) (leaf 3416479))))) (.fork (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3514795) (.fork (leaf 3547567) (leaf 3383707)))) (.fork (.fork (leaf 3178761) (leaf 3211529)) (.fork (leaf 3227913) (.fork (leaf 3326217) (leaf 3178765)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3195149) (leaf 3244301)) (.fork (leaf 3162383) (leaf 3211535))) (.fork (.fork (leaf 3457297) (leaf 3178773)) (.fork (leaf 3227925) (.fork (leaf 3277077) (leaf 3211543))))) (.fork (.fork (.fork (leaf 3277079) (leaf 3424537)) (.fork (leaf 3490073) (leaf 3522841))) (.fork (.fork (leaf 3162395) (leaf 3195163)) (.fork (leaf 3244315) (.fork (leaf 3277083) (leaf 3326235)))))) (.fork (.fork (.fork (.fork (leaf 3391773) (leaf 3522845)) (.fork (leaf 3359007) (leaf 3522847))) (.fork (.fork (leaf 3178785) (leaf 3211553)) (.fork (leaf 3244331) (.fork (leaf 3375405) (leaf 3391789))))) (.fork (.fork (.fork (leaf 3440941) (leaf 3457325)) (.fork (leaf 3522861) (leaf 3408175))) (.fork (.fork (leaf 3457327) (leaf 3522863)) (.fork (leaf 3375413) (.fork (leaf 3391797) (leaf 3424565)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3473717) (leaf 3506485)) (.fork (leaf 3522869) (leaf 3359035))) (.fork (.fork (leaf 3391803) (leaf 3440955)) (.fork (leaf 3473723) (.fork (leaf 3522875) (leaf 3350935))))) (.fork (.fork (.fork (leaf 3375425) (leaf 3408193)) (.fork (leaf 3440961) (leaf 3473729))) (.fork (.fork (leaf 3506497) (leaf 3522881)) (.fork (leaf 3547567) (.fork (leaf 3178821) (leaf 3195205)))))) (.fork (.fork (.fork (.fork (leaf 3227973) (leaf 3342661)) (.fork (leaf 3162439) (leaf 3211591))) (.fork (.fork (leaf 3227975) (leaf 3260743)) (.fork (leaf 3293511) (.fork (leaf 3342663) (leaf 3162443))))) (.fork (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3260747) (.fork (leaf 3342667) (leaf 3457357)))) (.fork (.fork (leaf 3178833) (leaf 3211601)) (.fork (leaf 3342673) (.fork (leaf 3277139) (leaf 3342675)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3490133) (leaf 3178841))) (.fork (.fork (leaf 3277145) (leaf 3178845)) (.fork (leaf 3342685) (.fork (leaf 3211615) (leaf 3277151))))) (.fork (.fork (.fork (leaf 3293535) (leaf 3318163)) (.fork (leaf 3408225) (leaf 3490145))) (.fork (.fork (leaf 3514795) (leaf 3309923)) (.fork (leaf 3391845) (.fork (leaf 3424613) (leaf 3457381)))))) (.fork (.fork (.fork (.fork (leaf 3178857) (leaf 3211625)) (.fork (leaf 3309929) (leaf 3342697))) (.fork (.fork (leaf 3457387) (leaf 3211631)) (.fork (leaf 3244399) (.fork (leaf 3285391) (leaf 3309935))))) (.fork (.fork (.fork (leaf 3342703) (leaf 3408241)) (.fork (leaf 3441009) (leaf 3457393))) (.fork (.fork (leaf 3482023) (leaf 3359091)) (.fork (leaf 3252619) (.fork (leaf 3375481) (leaf 3408249)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3506553) (leaf 3539321))) (.fork (.fork (leaf 3187075) (leaf 3219847)) (.fork (leaf 3375485) (.fork (leaf 3391869) (leaf 3416479))))) (.fork (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3506557) (leaf 3539325))) (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (.fork (leaf 3539327) (leaf 67)))))) (.fork (.fork (.fork (.fork (leaf 195) (leaf 1138695)) (.fork (leaf 9663807495) (leaf 10200743943))) (.fork (.fork (leaf 10201653272) (leaf 10603446279)) (.fork (leaf 11678048302) (.fork (leaf 12214255623) (leaf 12214919222))))) (.fork (.fork (.fork (leaf 12483354682) (leaf 12886007872)) (.fork (leaf 1695751) (.fork (leaf 14227767303) (leaf 14228185172)))) (.fork (.fork (leaf 15033171975) (leaf 15033491552)) (.fork (leaf 15301640199) (.fork (leaf 15301927012) (leaf 16107233392)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16644104312) (leaf 16912449543)) (.fork (leaf 16912539772) (leaf 11678081070))) (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 12483387450) (.fork (leaf 12886040640) (leaf 14228217940))))) (.fork (.fork (.fork (leaf 15033524320) (leaf 15301959780)) (.fork (leaf 16107266160) (leaf 16644137080))) (.fork (.fork (leaf 16912572540) (leaf 83572547584016)) (.fork (leaf 95667175669776) (.fork (leaf 100065222246416) (leaf 102264245534736)))))) (.fork (.fork (.fork (.fork (leaf 105562780467216) (leaf 123154966773776)) (.fork (leaf 131951059927056) (leaf 138548129792016))) (.fork (.fork (leaf 95667712540696) (leaf 100065759117336)) (.fork (leaf 102264782405656) (.fork (leaf 116558433779736) (leaf 123155503644696))))) (.fork (.fork (.fork (leaf 138548666662936) (leaf 100066161770526)) (.fork (leaf 123155906297886) (leaf 138549069316126))) (.fork (.fork (leaf 100067235512366) (leaf 105564793733166)) (.fork (leaf 123156980039726) (.fork (leaf 125356003328046) (leaf 131953073193006)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 102266795671606) (leaf 105565330604086))) (.fork (.fork (leaf 12214460470) (leaf 13893025846)) (.fork (leaf 116560447045686) (.fork (leaf 123157516910646) (leaf 125356540198966))))) (.fork (.fork (.fork (leaf 131953610063926) (leaf 136351656640566)) (.fork (leaf 138550679928886) (leaf 105565599039546))) (.fork (.fork (leaf 116560715481146) (leaf 123157785346106)) (.fork (leaf 125356808634426) (.fork (leaf 131953878499386) (leaf 136351925076026)))))) (.fork (.fork (.fork (.fork (leaf 138550948364346) (leaf 131954281152576)) (.fork (leaf 136352327729216) (leaf 138551351017536))) (.fork (.fork (leaf 15034081376) (leaf 16912449615)) (.fork (leaf 16913129596) (.fork (leaf 123159530176596) (leaf 125358553464916))))) (.fork (.fork (.fork (leaf 138552693194836) (leaf 125359358771296)) (.fork (leaf 136354475212896) (.fork (leaf 138553498501216) (leaf 131956697071716)))) (.fork (.fork (leaf 136354743648356) (leaf 138553766936676)) (.fork (leaf 136355548954736) (.fork (leaf 138554572243056) (leaf 138555109113976)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 33] (by decide)),⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 9, 33] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 33] (by decide)),⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩,⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 18, 34] (by decide)),⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 19] (by decide)),⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [7, 21, 37] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩,⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),⟨(m.upC 5 1 [7, 1, 13] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.upC 5 1 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 13, 37] (by decide)),⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 13, 37] (by decide))⟩⟩⟩,⟨⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(m.sepC 7 (by decide)),(m.upC 7 0 [5, 15, 39] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [6, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [12, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 24] (by decide)),⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 25, 41] (by decide)),⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 41] (by decide)),⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 10 (by decide)),(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)),⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 11 0 [9, 15, 27] (by decide)),(m.upC 11 0 [9, 15, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 3] (by decide)),⟨(m.upC 11 1 [10, 9, 27] (by decide)),(m.upC 11 1 [10, 9, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [10, 3, 43] (by decide)),(m.upC 11 1 [9, 15, 3] (by decide))⟩,⟨(m.upC 11 1 [9, 27, 43] (by decide)),⟨(m.upC 11 1 [15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 8] (by decide))⟩,⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 14, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [14, 28, 44] (by decide)),⟨(m.lowC 12 0 [13, 14, 8, 4, 28] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 28] (by decide)),(m.upC 12 1 [13, 14, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 8, 28] (by decide)),(m.upC 12 1 [13, 8, 44] (by decide))⟩,⟨(m.upC 12 1 [13, 28, 44] (by decide)),⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩,⟨(m.sepC 13 (by decide)),(m.upC 13 0 [12, 9, 5] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),⟨(m.upC 13 1 [12, 9, 5] (by decide)),(m.upC 13 1 [12, 9, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 13 1 [12, 5, 29] (by decide)),(m.upC 13 1 [15, 29, 45] (by decide))⟩,⟨(m.upC 13 1 [9, 5, 29] (by decide)),(m.upC 13 1 [9, 29, 45] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [5, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 30] (by decide))⟩⟩,⟨⟨(m.upC 14 0 [15, 12, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),⟨(m.upC 14 1 [15, 12, 46] (by decide)),(m.upC 14 1 [15, 10, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [12, 10, 6] (by decide)),(m.upC 14 1 [12, 10, 30] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩,⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 31, 47] (by decide)),⟨(m.upC 15 0 [13, 11, 31] (by decide)),(m.upC 15 0 [13, 7, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [13, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [11, 31, 47] (by decide)),⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 47] (by decide)),⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [13, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [13, 11, 47] (by decide)),(m.upC 15 1 [13, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.sepC 16 (by decide))⟩,⟨(m.upC 16 0 [17, 20, 0] (by decide)),⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [17, 24, 0] (by decide)),(m.upC 16 1 [17, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 0 [21, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 23] (by decide)),(m.upC 19 1 [18, 23, 3] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 27, 51] (by decide)),(m.upC 19 1 [18, 3, 51] (by decide))⟩,⟨(m.upC 19 1 [17, 23, 27] (by decide)),⟨(m.upC 19 1 [17, 23, 3] (by decide)),(m.upC 19 1 [17, 23, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 19 1 [17, 27, 3] (by decide)),(m.upC 19 1 [17, 27, 51] (by decide))⟩,⟨(m.upC 19 1 [17, 3, 51] (by decide)),(m.upC 19 1 [23, 27, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [23, 3, 51] (by decide)),(m.upC 19 1 [27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 22, 52] (by decide)),⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 52] (by decide)),⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 23, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 0 [20, 23, 53] (by decide)),(m.upC 21 0 [20, 17, 5] (by decide))⟩,⟨(m.upC 21 0 [20, 17, 53] (by decide)),⟨(m.upC 21 0 [20, 5, 53] (by decide)),(m.upC 21 0 [23, 17, 29] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 21 0 [23, 17, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 5, 53] (by decide)),⟨(m.upC 21 1 [17, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 0 [23, 20, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 20, 6] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 54] (by decide)),⟨(m.upC 22 1 [23, 18, 30] (by decide)),(m.upC 22 1 [23, 18, 6] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [23, 30, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 30] (by decide)),(m.upC 22 1 [20, 18, 6] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 31, 55] (by decide)),⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 7, 55] (by decide)),⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 24 1 [25, 26, 28, 16, 8] (by decide)),(m.upC 25 0 [24, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),⟨(m.sepC 27 (by decide)),(m.upC 27 0 [25, 31, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [25, 31, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩,⟨(m.upC 27 0 [31, 11, 59] (by decide)),⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))⟩⟩⟩,⟨⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 28 1 [29, 30, 24] (by decide)),(m.upC 28 1 [29, 30, 60] (by decide))⟩,⟨(m.upC 28 1 [30, 24, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 31, 25] (by decide)),(m.upC 29 0 [28, 31, 21] (by decide))⟩,⟨(m.upC 29 0 [28, 31, 13] (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 25, 21] (by decide)),(m.upC 29 0 [28, 25, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 61] (by decide)),⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [31, 25, 21] (by decide)),(m.upC 29 0 [31, 25, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 21, 13] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [25, 21, 13] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [21, 13, 61] (by decide)),⟨(m.upC 29 1 [28, 21, 13] (by decide)),(m.upC 29 1 [28, 13, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 29 1 [28, 31, 25, 21, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 14, 62] (by decide)),⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩,⟨⟨(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide)),(m.upC 31 0 [27, 23, 15] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)),⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [35, 42] (by decide)),⟨(m.upC 34 0 [35, 50] (by decide)),(m.upC 34 0 [42, 50] (by decide))⟩⟩⟩,⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 3] (by decide)),⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 39, 3] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 51] (by decide)),⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [37, 44] (by decide))⟩⟩,⟨⟨(m.upC 36 0 [37, 52] (by decide)),(m.upC 36 0 [38, 44] (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩,⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩,⟨(m.upC 37 0 [36, 39, 33] (by decide)),⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 0 [36, 39, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 0 [36, 53, 5] (by decide))⟩,⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)),⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 53, 5] (by decide)),⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [35, 55, 7] (by decide))⟩,⟨(m.upC 39 0 [47, 55, 7] (by decide)),⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [37, 35, 47] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 7] (by decide)),⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [47, 55, 7] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 41 (by decide)),(m.upC 41 0 [43, 45, 9] (by decide))⟩,⟨(m.upC 41 0 [43, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [43, 40, 34] (by decide)),⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 58] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.lowC 43 0 [42, 47, 35, 59, 11] (by decide)),⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 59] (by decide)),⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [35, 59, 11] (by decide)),⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.sepC 44 (by decide))⟩⟩⟩,⟨⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 0 [46, 40, 36] (by decide)),⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 0 [40, 36, 12] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 44 0 [36, 60, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),⟨(m.upC 45 0 [44, 47, 41] (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 37] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 13] (by decide)),⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 47, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 61] (by decide)),⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [44, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [47, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [41, 61, 13] (by decide)),⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),⟨(m.upC 46 1 [47, 44, 42] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)),⟨(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 15] (by decide))⟩,⟨(m.upC 47 0 [46, 43, 39] (by decide)),(m.upC 47 0 [46, 43, 15] (by decide))⟩⟩,⟨⟨(m.upC 47 0 [46, 39, 15] (by decide)),(m.upC 47 0 [45, 43, 39] (by decide))⟩,⟨(m.upC 47 0 [45, 43, 15] (by decide)),⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),⟨(m.upC 47 1 [46, 43, 63] (by decide)),(m.upC 47 1 [46, 39, 63] (by decide))⟩⟩⟩,⟨⟨(m.upC 47 1 [45, 43, 63] (by decide)),(m.upC 47 1 [45, 39, 63] (by decide))⟩,⟨(m.upC 47 1 [43, 39, 63] (by decide)),⟨(m.upC 47 1 [43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.sepC 48 (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩,⟨(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [50, 52, 56] (by decide)),⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 53, 33] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [51, 53, 33] (by decide)),(m.upC 49 1 [53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩,⟨⟨(m.upC 50 0 [51, 48, 34] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [54, 58, 34] (by decide)),⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [48, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [58, 34, 18] (by decide)),⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩,⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),⟨(m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)),(m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 59] (by decide)),⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [59, 35, 19] (by decide)),⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),(m.sepC 52 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩,⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 37, 21] (by decide)),⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [55, 52, 62] (by decide)),⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 50, 62] (by decide))⟩,⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 50] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 62] (by decide))⟩,⟨(m.upC 54 1 [52, 50, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 0 [54, 53, 51] (by decide)),(m.upC 55 0 [54, 53, 23] (by decide))⟩,⟨(m.upC 55 0 [54, 51, 39] (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [53, 51, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 63] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 55 1 [54, 63, 39] (by decide)),(m.upC 55 1 [54, 63, 23] (by decide))⟩,⟨(m.upC 55 1 [53, 51, 63] (by decide)),(m.upC 55 1 [53, 63, 39] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [53, 63, 23] (by decide)),(m.upC 55 1 [51, 63, 39] (by decide))⟩,⟨(m.upC 55 1 [63, 39, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩,⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩,⟨⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 50] (by decide)),⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩,⟨(m.upC 59 0 [58, 51, 43] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [58, 63, 51] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [58, 63, 43] (by decide)),(m.upC 59 1 [57, 63, 51] (by decide))⟩,⟨(m.upC 59 1 [57, 63, 43] (by decide)),⟨(m.upC 59 1 [63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 52] (by decide)),⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 28] (by decide)),⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 52, 28] (by decide)),⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [60, 45, 29] (by decide))⟩,⟨(m.upC 61 1 [63, 53, 45] (by decide)),⟨(m.upC 61 1 [63, 53, 29] (by decide)),(m.upC 61 1 [63, 45, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 61 1 [57, 45, 29] (by decide)),(m.upC 61 1 [53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩⟩,⟨⟨(m.upC 62 0 [60, 46, 30] (by decide)),(m.upC 62 0 [54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 62 1 [63, 60, 54] (by decide)),(m.upC 62 1 [63, 60, 46] (by decide))⟩⟩,⟨⟨(m.upC 62 1 [63, 60, 30] (by decide)),(m.upC 62 1 [63, 54, 46] (by decide))⟩,⟨(m.upC 62 1 [63, 54, 30] (by decide)),⟨(m.upC 62 1 [63, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 63 1 [62, 61, 59] (by decide)),(m.upC 63 1 [62, 61, 55] (by decide))⟩,⟨(m.upC 63 1 [62, 61, 47] (by decide)),(m.upC 63 1 [62, 59, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [62, 59, 47] (by decide)),(m.upC 63 1 [62, 55, 47] (by decide))⟩,⟨(m.upC 63 1 [61, 59, 55] (by decide)),⟨(m.upC 63 1 [61, 59, 47] (by decide)),(m.upC 63 1 [61, 55, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [59, 55, 47] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide)),(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))⟩⟩,⟨⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)),(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩⟩,⟨⟨(m.conC 3 (by decide)),(m.bitC 0 4 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩⟩⟩,⟨⟨(m.bitC 3 0 (by decide)),(m.bitC 3 1 (by decide))⟩,⟨(m.bitC 3 2 (by decide)),⟨(m.bitC 3 5 (by decide)),(m.bitC 5 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 5 1 (by decide)),(m.bitC 5 2 (by decide))⟩,⟨(m.bitC 6 0 (by decide)),(m.bitC 6 1 (by decide))⟩⟩,⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 9 0 (by decide))⟩,⟨(m.bitC 9 2 (by decide)),⟨(m.bitC 9 3 (by decide)),(m.bitC 10 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 10 3 (by decide)),(m.bitC 11 2 (by decide))⟩,⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩⟩,⟨⟨(m.bitC 12 0 (by decide)),(m.bitC 12 1 (by decide))⟩,⟨(m.bitC 12 2 (by decide)),⟨(m.bitC 12 3 (by decide)),(m.bitC 12 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 13 1 (by decide)),(m.bitC 13 5 (by decide))⟩,⟨(m.bitC 14 0 (by decide)),(m.bitC 14 5 (by decide))⟩⟩,⟨⟨(m.bitC 15 0 (by decide)),(m.bitC 15 1 (by decide))⟩,⟨(m.bitC 20 2 (by decide)),⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 21 5 (by decide)),(m.bitC 22 1 (by decide))⟩⟩,⟨⟨(m.bitC 22 3 (by decide)),(m.bitC 22 5 (by decide))⟩,⟨(m.bitC 25 0 (by decide)),⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩,⟨(m.bitC 25 5 (by decide)),(m.bitC 28 0 (by decide))⟩⟩,⟨⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩,⟨(m.bitC 28 3 (by decide)),⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩,⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩⟩,⟨⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩,⟨(m.conC 11 (by decide)),⟨(m.bitC 33 0 (by decide)),(m.bitC 33 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 33 2 (by decide)),(m.bitC 33 5 (by decide))⟩,⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩,⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩,⟨(m.bitC 34 4 (by decide)),⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 3 (by decide)),⟨(m.bitC 36 5 (by decide)),(m.bitC 37 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 39 0 (by decide)),(m.bitC 39 1 (by decide))⟩,⟨(m.bitC 39 5 (by decide)),⟨(m.bitC 40 3 (by decide)),(m.bitC 40 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 41 4 (by decide)),(m.bitC 43 0 (by decide))⟩⟩,⟨⟨(m.bitC 43 3 (by decide)),(m.bitC 45 0 (by decide))⟩,⟨(m.bitC 45 5 (by decide)),⟨(m.bitC 46 1 (by decide)),(m.bitC 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 46 4 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 47 1 (by decide)),(m.bitC 47 4 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.bitC 48 4 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 51 0 (by decide)),(m.bitC 51 1 (by decide))⟩,⟨(m.bitC 51 4 (by decide)),(m.bitC 51 5 (by decide))⟩⟩,⟨⟨(m.bitC 52 3 (by decide)),(m.bitC 54 1 (by decide))⟩,⟨(m.bitC 54 2 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 54 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 54 5 (by decide)),(m.bitC 55 1 (by decide))⟩,⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.bitC 56 0 (by decide))⟩,⟨(m.conC 2 (by decide)),⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 61 0 (by decide)),⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩,⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩,⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),⟨(m.pairC 2 0 26 0 (by decide)),(m.pairC 2 1 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 1 31 0 (by decide))⟩,⟨(m.pairC 2 0 38 1 (by decide)),⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩,⟨(m.pairC 2 0 49 0 (by decide)),⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩,⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 26 0 (by decide)),(m.pairC 4 1 26 0 (by decide))⟩,⟨(m.pairC 4 1 28 0 (by decide)),⟨(m.pairC 4 1 31 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩,⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩,⟨(m.pairC 7 0 22 0 (by decide)),⟨(m.pairC 7 0 26 0 (by decide)),(m.pairC 7 0 28 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 31 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩,⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 26 0 (by decide))⟩,⟨(m.pairC 11 0 28 0 (by decide)),⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 14 0 26 0 (by decide))⟩,⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 26 0 (by decide)),(m.pairC 22 0 31 0 (by decide))⟩,⟨(m.pairC 22 0 47 0 (by decide)),⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩,⟨(m.pairC 26 0 28 0 (by decide)),(m.pairC 26 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 38 0 (by decide)),(m.pairC 26 0 38 1 (by decide))⟩,⟨(m.pairC 26 0 41 0 (by decide)),⟨(m.pairC 26 0 47 0 (by decide)),(m.pairC 26 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 55 0 (by decide)),(m.pairC 26 0 59 0 (by decide))⟩,⟨(m.pairC 26 0 61 0 (by decide)),(m.pairC 28 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩,⟨(m.pairC 28 0 49 0 (by decide)),⟨(m.pairC 28 0 55 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 31 0 55 0 (by decide))⟩,⟨(m.pairC 31 0 59 0 (by decide)),(m.pairC 31 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩,⟨(m.pairC 38 1 61 0 (by decide)),⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩,⟨(m.pairC 47 0 59 0 (by decide)),⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 55 0 59 0 (by decide)),⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,46182978195466,151736094461963,81369497767948,151738241945613,310099059052558,327691245096975,362875617185808,433244361363473,327692318838802,362876690927635,433245435105300,362878838411285,433247582588950,433251877556247,50583172648986,59379265671195,182526178594844,332092513292317,340888606314526,464033908625439,464034445496352,393666775060513,464035519238178,94567933251619,367281180872740,376077273894949,393669459939366,499222576205863,376077810765864,499223113076777,499224186818602,23356280875,27651248172,27651706925,57720213551,62015180848,62015639601,57718050866,62013018163,178140481753141,195732667797558,230917039886391,160547220000824,195734815412281,230919187501114,178140479787067,230921334984764,459649822396477,477242008440894,512426380529727,442056560644160,512428528144449,512430675628098,512426378563651,24430153796,28725121093,24430219334,398961164933269543421546568,58794086473,63089053770,55033827403,63089512524,63086891085,34536232497912903700559,178141555494992,204530908565585,239715280654418,178141553659987,204529834561620,169343313154133,239718501879894,204529832726615,239714204815448,459650896138329,486040249208922,459650894303323,486039175204956,521223547293789,450852653797470,521227842523231,486039173369952,521223545458785,21745864803,25503961189,29798928487,21206896745,408630210234900743977504874,32174977212080062009451,208931102888044,195736424386669,477245766996078,490440443531375,543217001664624,477245765030001,490439906529394,472846644777075,543218612277364,490439904563317,543216462696566,208932176760951,204533591281784,208931639627897,208931637792890,200133397287035,270504288948348,490441517404285,486042933760126,490440980271231,490440978436224,427975384820241810414702721,230925093933186,244119770468483,261713567125636,512434434576517,525629111111814,543221297156231,512434432610440,525628574109833,508035312357514,543222907768971,525628572143756,543220758188173,244120844341390,244120305373327,525630184984720,521231599505553,525629646016658,31947657363,33021399188,31408623765,33021464726,31947067543,31946543256,31945494681,33020809370,33020285083,33019236508,26577834141,26576785566,22281818271,3664450022650534889795930886304,66311590049,67385331874,65774129315,65773605028,65772556453,67385397414,66311000231,66310475944,66309427369,67384742058,67384217771,67383169196,60941766829,60940718254,56645750959,302267762492004626020765872,274910391472305,266113224183986,266113223659699,266113222611124,274909317206197,274909316681910,274909315633335,257312835670200,257312834621625,257308539654330,556419732115643,547622564827324,547622564303037,556418657849534,556418657325247,538822176313536,279308438048961,266113761120450,266113760596163,279307900653764,279307900129477,560817778692294,547623101763783,547623101239496,560817241297097,560817240772810,279309511921867,274910928015564,274910927491277,274910926442702,279308974526671,279308974002384,279308972953809,270508584964306,270504289997011,556420268658900,556420268134613,556420267086038,560818315170007,560818314645720,560818313597145,552017925607642,552013630640347,30507002302834934255472677865918686,379611858025047785011482848,25962752060549764190503218990452962,3723878398533908715133967536356,33945864616760112255207,295012731564574974149791977,25962752021863252519119547878772971,2476109802223759500190707257580,27451673835331179581679,394127675786517427570020594,2047355393945470920762701143535250233823483,3367337155829698736959615799548,311907879299243541086212350,23909610725211147211007,2416152833,4026765571,6174249220,10469216517,36780085511,38390698249,40538181899,44833149197,3490025743,4026896657,7248122131,11543089429,37853958423,38390829337,41612054811,45907022109,129756600832286,116561923903775,116561923379488,129756063437089,129756062912802,411265404080419,411265403556132,391704363136410020340699429,391706724319651455163306278,391706724463766643239162151,33650680691584670011688,31289353326164871090473,33650536567599693697322,394124871286943072905269547,33945864629959086248236,200133935993133,472847183614254,481643276636463,468448598135088,481643813507377,472846644646194,481642737668403,235322603573556,508035851194677,516831944216886,503637265715511,516832481087800,508035312226617,516831405248826,2525699939344351588937154597180,25962752079892577304348280902127934,25962752060549764262585005237047616,111413072193,101210296642,229719520423821942130184515,110874169668,86178107717,3050428136091370625695794991430,220047817025446136090661191,37635807919851809476937,379619974628471217820340555,305892768649057683332469069,2079954478262363281442927645006,2079965361398734984301899256143,111947714901,111411237210,86177911131,111947911518,102821106015,110876397920,3050432971794649084212494340497,139587144321126226558567657786004550357399794487698,295010370093067964573847955,51629088899282090330785778132866702711527818811641815474016662,20203726429766389912307142815322524,1355847134209370827120844897446015191421346,114094936483,4209126706414113260082641113508,29856974723800339790458176694391205,27599554015103870439847,25070326037989090763931326180463018,461828554846805744978694572,461828554846755158853521838,422945496753347390813603207784044918874514273132703010244718399939,763345969816034519142784738221730745060093661128888785,2505819153354804591958427275731,494455678061052546466845141,2525699944067294602927847412183,115708039640,24339961177120204072243441976840666,23041778044314926414897535674814940,1388516236492808313351990519526440697008606,7871627508185490390775599541243885125621484152814031409643,960892029807799119967724553442205806056494981419962866,149815069396956313493182174110342238733750488338938,2367220645020199975997378335227,305886127118506420990579196,10078421087032370346854159505767097042897586297927873663487]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 86252150487512918815135612773068259391468165121823320801606061587134061178007041276339518832016424663092335542888387117854390853658088166861423784573641932347821631899435144849623930455466804720530954050981865488283796369649914086007833573362800692365614504501106609695954422883572832236642746683077825755791410300573559991797592851768674716696589253843103587083920032811479271310628658562128774240384549247419834688147760435480423003940607115815343059390168581985977819744943958428301046540805244259386500223112242079386477422054063843483022579444652256873314007066022213584898479893917331640081093496615939218128821514470316427144179432857029150342174973296485060562470952232399532066874953709519408650756863794920143650235822913790101489819238766974248604582093995688823471119471018903106261349924269421044034123728401875223383278050128761499668253256177153694396959501267511299979427974119028584760541842053954033981193725164916176304340993192152556005502834267635776192176477617900450208274357921828295820233381382148859651588970368835832493541473563842686207677118624093124346760296621223939462946346902322746573004517194912796208751582995350767434666203875757612181121218369407968768427611702196957514272137040740089458124030156364496309104597578922920413294903602744187797117377287497740169951437478283176211234561222223406562700506206178814189624159390775513907771129914463702357433190449260645751943781360457233474988253385035788128418213700428095174584601250788478300853386790401572729670656691995228691817124574609327082341278833424326188834020839385329390053667672990366828859567960530259250107241547057186342832769577854196199599282317438241971421307203477408244010499681713184880092188572180718807029703202634921746457281995151185496904435427162636389668735258298366791688217850129637182358227312899008633887036949919769761290861094079624348825821250542018302988362631504539043212239478706741123103827501979786679404199630352146332049367575191628745639595838076736736942873769229299977270619947453054533898675660194891185110441929805662094148836201193315557309864572369727477461965174389843560796119431295014993376018817647738043549350711669608467102757881128320294979936428787631959380650348569673762426545981090463491835596652955507125744372113641130230977412312155823339998950081683351340346066351679073579063414976126802569741289073406927262323997291998916757497148305206677940530155191687586301169495945409438716997717607264788343151825952805347919310198666311249827608047641771403561282372344445119593865082999812051315341405714038317038131619494735231703518817123336297781366946680050733106743049833017808940975733042099504765200975932597529666949668383921444911492740282315928985655285076327724592063132898154652814450805929994791478899902989250620323904376131330429125052070942721353279709070132588589393055994583852707570744118661910541500063449051188067066140306429797690169600200832100068902260093422314171388231702133735465300256720286235639527491468485307010603389832105521480130807467641534858545391520493353291398676959550477136691033248263913486558605076847655532227530239682375976542354657403200780676532439883548102099196908823965824351121331631189264741831453346377535100842205297884527828227126444563913103773842898194760061963979854721241324090418498881340753525072970034061282645309750064865201075852708738291283294434336792821316833503841329198678057971931820009062136273692638575758292765281842932090893111770631424069045196817568531255330882313851173405170601683389777372967402540237693609753264566359804166670091675431115554224277612114609619291529803928151912357937143037144538557256669381270900854447760530116500442601720387003303191185955419121598567322229515039198466154811366887350431001824555831330050246800623410371719910989003112576367142791855824609870097981169622694843692139422305143358504307531786700976538821764070525669435101079701182112349390765541035190775196216004191213502796176172574233476065025526417363582757330694022467516324592935932368226359887807713304714222761590834491219744537077628362549863824061742819533916162)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [295012731600610359648588300,2060145022143449308805405741581,117296390357397353511685126152612004619517305623059,2476152119350389026202514690580,2476152119350389026210031047189,2139382855178826834701491671574,2436553755900015486631912182295,113021457066,82956423851,116241896108,116243075800,301056917940763964056212186,24989077512599129068293972283921115,6302379016025378069052332198330103261095630986186254095075,2416744296976998214624686019301,2060145021258005580073207730918,5709682305685905030576451060872606052309701353,291385511383846930658562795,36750364204313750999789,461828554846805749273662191,295010370147117758516138737,85080409585223917500413821525277938418,2387033736919700929549111399155,278084965896596592349352693,2228553225847193157073919120119,291386101679666085457367801,3060342529211794655077981491962,85080896343200216257398988732896514814,2198811229291259196762999067392,102823138050,2416750342639168027681126224644,102286267141,113023685382,102284235527,102284432140,3773395991840173693419877045005,696981374102783336584288512231770890441486,2466273990020326973536880857872,110337495826,696979375635865440794415236090395668845332,478750269027835068952154901,304681923214942141158134551,484784271504135513069196071,23446762641284667271572897463931696,1176138162766888997800771006289238808531771,102285480765,3819501137640592191,9220600760447984334430133348016086413487491224291411956549,340180125056716757179786569046828689684630977370309526157919144704361386611529,21013150787415266745880804713435985,3773396000105323967912179667876,574752334178395377307116145930586641301429215627219900,22473206980309387091223429402203076,2198811231504886504404969624517,184103351417151874744508335306725004239,113022505936,3783299521305122794240196154321,2466236504464184582819367490516,470287788290532664729211862,105505985495,1938474340153056681989179226570437772317657,470277161668759962972722138,67797605706495997883648211980384343006,301058836672367999631791071,680625883360314897316262491129409117262827,84567036909,302266286590364541470970863,102283777008,696981374102704108421036125896660724356085,302266581756288517379789814,105505788919,3723878399419406515649801622520,70456386216624327301416111297609929721,3783299521305176837435724600316,85080896432399607344244718279998706686,3763492480381354750471275680767]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2028419066588476541241362275998598815501347806360687628854534186774340748136649380700114367417670103642884812318645933102481973563995315993716157158812815976373947116071794443232589916761344766931138967311372678517703726032506034613678235129878979903253305623087429880963933756622567550430603386573604695858046803678452195592909368992099080697481449419305011766958568940945216453873167366523173253587727501449775815157279179276536069950102580706976647806141805070997870344781650022782778541756411326819865013212577183016379897277083692474685905334657008868689103952693338100666495253132080004721088545168321327722455304137856176652976484242380406845824047077786172723441748039394726721706002419754296155445316959142620242503452693745625964059598770559544767816229201953644924929686547831323036575330105237144593008391728248842850844785959267580183603985385127737169454964491647535946903918757280623823839144558469920277678206596420194871717416516658605714235901683700454755899272974118094287666597193082865194657792152696964702955282319538100860493934232301432738956801251322791803879702006469139429742060088512510487874135601109118232483015402214730782744394520059648684369831816241583203668726064062203313216622785195284408001948146271615456947094162625824486034449122285814080725157923805052172511583279680326277508711240637469728174528023544601351561807794631082345262983784550010549360504135575352283142911995748210854292726139212134501408859029856763044451710703385682409765407284928862485003124726239248677655826142273221648118774539808992577052838966861316355988449271192611966148943561220518468571710888105078216645897345926528557139881955232364620588754216130521296527297036558289479032525003642299945047500485778015388779015333477249707364661362412778402603812096320217625386626328926323098543464773950590193992885299282321325400572172116040574871494014708399000971505509191461756813821685742232350724131181085159076317693692246532128384929301420206902297886014765871095305962101764410419629810486090181085229818020654915533503539770189763391859243047075693696158336881898265142063126141068435147582279540202558076906155281896433855315625711175513905940369594462214012793974128510994450864745402704628208804585401658537681105878590175536762901516926027394480160149033725357397326085327986479796826878917814974604785966539883970324256463103037443196823111161383674053341126485079924269553875620797931690567318021174896928649415643233991036546699278540073400823929627251397249846799818360786668131491063433352880387121507858128726528849332695852673068590456963708907663006140372572125880504342964764003170719789977228043252425095037783024788200486739495794560661927223377164392737331749023468696356635662444067137710422494495707216770621380318432040591624065735844803187503742332013298771882652667544070206087882836060945866173690910898377182752243533199283326556974508735977960046665700756932678891606213192896670118657773800422533573541577311156979959973925994731304073114715995442210790377192922215840841922016023338197529671549240703561041259878784976873)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [111948764162,37192869928888724755460,301056475002715806500066310,85080896432400817007898058263906489353,3050424501049752422387882791946,102286005260,3773395998924588214412358718477,111950074895,4129922732009881355041239864336,3793203041324257920268678075409,102284039186,3773381483992414502928971338771,25475964356764217491936660864537624,3525797111177821447951515522073,114095002650,3723878399419406515654096589890,10385831768338971542009828030420046,2357267556681259363553881134189,1881880445346907620353327535214,32616672055589132178545,49819787743150287956731773945483030479549438658495135785325848,46773449806549502104435078530350984275945695024413,2139382855178826834700954801438,696982703330274003277621201394617241900328,1733320387077744279796490442028,297430878405763610013013346,3050428136091370625695795516771,3773381483992360453135567820176,38570976228060487114334887179820666991137379500237158307239355,3169281252668854067275066938819,24339961177118580650671964993721836,28383000855723994707967858474260097750662293484596947961656278604983703036,15603719736022676552395083061200002980542316899701082716392909394034476928447986177535]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 22729410264926461743888872431230702797391632678619528737274617140645564814147172660656359911341381931632213509269786103111419309420738179601539382590032176753223357178189033278932650531373709593278838925723823475890831459907427295657398082639810443450381552644891068787944453579772212694324877602088910750454832855052019964125415919081883888827320083899262326895108381939378084008135158483204215732766980255620349589011918997701224743515522128779823032315205768192412339229798359712543890262288889570743009577162602466571236944572602810370546191023512751278217552118184774507816568675549076231165772527306932103215180126926414955067000556212808752724536276784533232342487998330353518151822261136156591173768139262682309468824829346978725855810086943825450890358253804462586253569192663888817436880456104667669634626891846469065748933252026706529615242231965345500756080875502322722342774156635843990287869852912552461261666533710221271886680072743336711448860510786489919595891923481490157130101565141324128607404078632085345217338571124927391875918488907862172403876421080711914198094803385389126040915913993327786505112136292952685207311808827237962929785387107618665199103973617774734390262642988590700314586180975916654459304070488192662571647311447523103146337908537783746343882946890891311600754518404310649706968719944229085126890352854519904550979846544623391451087465935668293160151680246391891146249404943149418749564006658962041499295948578940454564409360514655782533315083465477682883743262583944636394718777549474728519831911139433396814852642344939330298622859750750700556539306981385367165689318389980739048267685537730062968443612266126711443775538582930922174584161787949586822597498005044701855550631781854904136441626583755887924606707060477708829351822403044281640567238248297540454771066264908934627405684043701127044284549683498794516621251207844372847929409269061478033947796339498003658457881334166067832565289896477277544960376524584291037429798026594937491426765109926996106272451010403816224766198716580159334221588396757471703170623950340474375692863256750728870069092928328588629055636749651402903709515186844072039442984937208906977663091711536867631062362923187809849349764246439198587605964237586385135929701359710164620262862018389781936295822531292787817543972404477388417673327146181215716907251240501552233062949409102173104275520874025418729549044335104217372519285538567957289437452107093058280171943276233915235280316047152415190192927147365149762227794920242161801075972713235834076970706183294286995197990899054738047400877068341049264328060684298288494491901652277955650736257970116963856157135761056311628480737460221993791474099864153840167266315294405319205257560404054170098854941870102629821372858787562281960592543821733006542646283991439475702214463723034496931330877845832983916559834788762815029624175315375955819426128391887803254758891943001346022)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [51627593042941652016716481299366838407386917026500777725040201,1822452069906183584195434550858,1733320387077744297390018795083,696981374102783336584288512231770889918029,26043228021892487421968038046602836,3763492480381408740881655830101,2476152119350389026202514789978,25475914766626949163754738743678556,30830530399284500837764638853994077,5397395638355251557166957296275062692178433630,3179170265135377921183987668575,308312391481982579375969888,4120019211105230444888229418593,301058836456188620449814115,24989077542822864908519858592585316,3773395991840173693417729037925,70456386216624323759461067773664433769,111946929770,372358007887384040822150764,115170383469,461828554846790351815906927,3050356800613450082208637425265,3773371812585659403319760000629,1938453072505124126963317885601132298507895,479948568225676996370372219,30506011848043778176238361639556734,101210691199,479958604479581744309409409,70457359891139638563532955323616925316,696975387951878086046353748768250269406853,115168024198,696982703006230821012279327862065770960519,116242683528,3773381483992360453135567296137,30506011840789780536677421982455434,1938453072505124126963317885607733932201613,696982703574227489305465605738508566009486,301058836672297609680688785,114097165970,37635771961429442107028,30506011848043778176222966059931289,287750321236822341767763610,3723878398533908688737902827164,116242880157,3763492480676610742045980366496,115169990305,3773381488715303467134850045603,85080734083956028483959120700346537641,3060318349957280364977865234090,25962752021863695313052498836362924,25962752060549764298615999131326125,25962752060549764298616000473765551,253892933046530587658666959617190631088,3783299521305122734857977960113,102821303986,696982703330828645146361929322973008729782,696979375635865440794415236090395400509112,2416739461273719756106645018297,301058541308290038167606972,25962752089563983969367094224262847,213351479155282403686396023352931915463,3109780340941191465814249510600,3763492480381300654491941312202,25962752096817538850997489246410444,111947454157,86177650382,3179160593728676871368181159631,162184964378319173067663356096038966992,3763492480381408776077034002129,3050424501787622185336264857299,2476177510334501825987165656788,114094020309,113020540630,110873253591,28558900526089675536221329599469272,461828554846790343225611993,2466253429425821332610513901274,24583548243775866126092999677253345,372366714822651027402135266,372367305118461386107786979,116241766116,5397335743342004957008384139956039195459458789,25962752021863695313052503131985638,163514598081719703039442600895734028010,305893801864919384413312748,34831632655246777521902,1328621887211119427156409740855590621222642,3050424501049698372594478257909,111949289206,3624823851101936661010415195895,18824344290380910050531342291867386,297428516934256594264889084,285340734711801393967175422,696981374102783355927101626065837685217024,696981374102832873528673041276833650185985,252695751842387430690395907,680645824944624516937202231289189549872911,301057360662648111433389840,489630011036498777707058963,696982703249530651722115678330719162570517,3723878399124258614864468776728,32470161148251430590234,454574999821002989960435486,379620269776376397172643616,37192743583977506772772,3783299521304906568672933287717,26043881735241000870702729293338412,85080896283817780883480220993607145261,30992789678531565930450872033056558,696981374102783361978372380764608531011376,116241962802,114096772924,28337117550869238257470,302267467254038449236809536,11151701220486772758501950669691550193115928392,2545476756236518946122540259146,33649779844097590302540,85080409535713575534610490663407589198,35420667275173707650896,36601258895891119216466,26861378024972473800532,696982702356688631741398027796764844824406,383168100815253521239532163320635263188547134939371352,220045750990090086726932313,33059484033738884519771,288967363785980987213879133,3773371812585659403318149388126,4540129834176255840,23909772878986988361569,32321614270791040505699,3783299521305050712447506159460,37191986873674107361126,232139437269527187454072679,3763492480381300700669818607464,25962752021863695313034906650056553,696970071039894946381681397786508253992810,696982703574187872805471228394173193688939,25962752079892577412450068075026284,37191554706249824999278,34240472037204135483248,270826244341085788651362161,3773395996563116707419159271282,3763492480676610709047746140019,301058836672403184003356532,2139403409131531717223161403253,470287197922664710911760247,459410703171527897864083321,2505892906980809658449489991546,295012731564574974148908924,25962752021863695313052498836494205,33060384698677232179071,3723878399419406515654096590720,5709671416650001142840272022768066078206072705,2466254643221815541284275427202,2515764992124333304573670922116,2515764992124405362167708850053,2515784337298990773605037184902,2515784337298990668049773434759,2377133843235266642089476822920,301058983453612274676864905,308312538371300049725101962,278084522940498861035820939,2377115705658155273133265459084,2387030109256474003178350385037,2466258271770738340771894335374,2515764992124405432542895478671,2218641246004390518373517825936,2278072040624486938961631713169,2387030107042288224993598445460,391706724409732243803740053,3763492480381408751883483223959,2228553225847157128276899796888,33945288098829181196185,34535439789602838222746,27451890065298370402203,34535655962384952006556,31584104809011551475613,30108185121534821668766,31584104822205691008927,36159672105764133967778,406215605132538870822868899,340930363831955191593768868,340930363327552033328273317,360275538129070279925766054,442483380261475680100226983,336094070185633119124133800,319167042423477278177630121,319167042423459685991585706,324003335781555780356020139,423138205676134613663029164,20203726411630140876307549545764782,285340291935918021595535279,308308554216915279507527600,272040779628476411782600625,308303831273901288814712754,253902021312832249476519859,406213243949297436000262068,372364058473490014717515701,379621450313938522672109494,2971186666981249111185874327479,10385851615283154797068074528675768,10385851615283154761030480879687609,1267801729533547841065361479610,3723878398533908715125376587707,3763492480381408787059264886716,30830530401702795198816481860032445,3109856503562975099229216085950,35049271596843900279592537636476863,236630168396478300677392952305434892224,696981374102595161235098419262847787505601,493256788495342665231177666,493257378863210619048630211,493255017607924786206939076,483583611051007752809289669,488421675800973269150013382,4090301396164705704361229621192,4209126711137056274081923864522,4209143638755366494641562392524,113023031245,104430278606,105503954895,475112864947218479671547857,475123491568991181428037587,106577565652,106579531733,484794307758040261008234455,484794898125908214825687001,108727867354,489619974782594029768021980,109799380957,109798791134,282920816586825336115369951,282920816586825333967886304,282920816586825330209789921,282920816586825338262853602,282920816586825332357273571,282920816586825332894144484,282920816586825340410337253,34536232493508948858854,2317687329479273195238503946215,2317699420803901012157463730152,2317687330660261150323363223529,2495970040015913459524428306410,2317687329479453356818469427179,30255578934535570724844,34682797512225863112685,4863988760683452400,4863953572553267187,4863988756925356022,26861305962983342151673,26861594193359493863420,37339633152164432025598,166173054073294370488600783904666097663]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 52941660734453294191001587212216622183463602485792341356606986084852628316710414228517164013382136182998576206811856778866562478787137655641434682891642205573909185914505524404299135523418032393147988379729248058477352488163833449644563717076087117311773256941112513182321040145194539981129275128389136382156335404484339139819111618259814392354941352027695487709844150836393285577304005848807774233118608624047285600649244165685386182072704323354031817315142791892404252053838216551154170443625176036613030160441242806426125724551196211283069443751810194766605922657955010013798084803580359656434045031637624531877753197231826556570952600333469000966289812036094558529778117637042320467857556754966000590916462653990298178281490051948727714016495250473079020327161598181047235937152679366981860582403045910783834472792455221195125058708069744093519057346471095494801272530512622784876434555026430086957405635284977958378361596165520089555454822135707383763268964934003248616696457760050575147633692322470415120362983080440675079037576722112935235321006161912690764682492254883628113617078291548149166442829649014325904254710131816873727074078823843815841692408878784904127187590662470703818104149048475271425696480737743108286896442103463844637293848851092679680073883090308174239944317638989991647756830640692290825808561615219767175238856081389320281198374867744273251177778263672119427791954501054018166584804506432015899695935198443068554534918957755087189504196208288934223402672229029971675169287992565164257916362810957790750488940357006155588058281481269869784793442495740709372689857276016131797622999422691527760928304382487793467311231175665706582042406142682642457889515042485772474647989282629973939269513809620074030149061868303031115868287151633604208320325764053664513106305419111590991905960745763799764184260478715710727833932881584911247235671714135498349611523220275994435015392984802176872522779482962213458348702263521726618249658357110352846671790273622264420823287703544882639130134905910711933031989027046000656981409614317300863851275192877251983540457720967598386978441381374342204618011376519529210861163945244987305861586346435700938043080844031675219270655350362782712979086281022348803698005006929799908586858821123952514391263355556995907831161752525306825153037118373124554179537915044533452695660862205424624826902206143646763836642192456518223926101751238446585193225751549513127367810855020184845895180778062028528829488955096578447001314586839865507632630427893511865922039637461091582336659341535444981833576107251947995823645787706435616888466836167408172077491103560627959687134486138108341370401335710980055619105492206128721767292255917352478524906979039147762531481080846690217927712963160036539977081755203097164955391313108927220194518406500639657731455289458518932340900938971545518189559106536914826105108737179840711996463448867281772451274573562504699931306214465295326491405347857270889589434776431793533356198670728936419934886259979496651803009208740792063280763705472016836794943013406517110842002645974444970605994484985618116095538640992680363267262399641582608329749566093363369311914213537130997746449213247615493786599248110448217978552788312272197210888129177642256876865818151262026841627682022417369484198592529281220302640815382374107091574750152711311915426258931848399170339631875401015700318252399906463637972495585464256639136691145536252059519352989315667451325233296731417054328060963142634524000443136944029260300357589527602871812157103686319642892589156380722972969635237540265000407957528738716442502809866578440661197738166530380205643260924624470070466688116885903258411834645898965197381819577041408743288157217157082364193154995031686507155521763071002605098354293099069293923553391450185798823346160971005807465225114879396571026260046234010904076408104100557875984491577901894389143576973080823960284705349006287447338912893)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [20284796639806441709955100874315778,2505892906980683546669371758595,4169536812676645655879899420676,19797969280834683930489893802907655,35420883269812655396873,224887063195663911731533834,2080038451905889861829583647234448985888780,1802651074201737337725053769744,166173459780896683451945461498086234129,1733320387077744306186111588371,35569448322215824234520,302264220284781501363099676,2060145022143449308805405612061,2476148492572930182314990344224,19554600181095744058267587171194915,25962752096817538851023880478267428,2525695107773648276458404780069,34240472021809630517289,37488252071820866033707,2317670402009041363447322449964,26043881732822558899625518589286445,212695952162173332051800077193016940590,20447046011897116604632826269276208,34240327906621554661426,270825064199759061132023860,308308406480720952520775733,17363723544838128667951878656170038,3773396000105323926129932507191,2228560484715800079741590739000,85080734133505068915752721102109677627,2387034944959824519292576798781,37192960029468036307007,286545674791597047582169153,249913038346299138246847887147439757380,167502525477800362327216208234809530439,155537688445777277236316439441303083081,696981374102832883205835612903788915726413,302267467019820483630143567,85080896313483610685307660605618067537,2416739461273719753907621894228,27156778182317086840918,268409573888093161519683672,2545499734240176183113789085786,25962752089563983969364895201007707,162184639830051325739460439622682810460,2129510768264001333967905724509,308313128739168002200246367,1388516236492808304884934251011050584086627,308312391481982578569746532,32764300128355721910374,34978161647371867461735,2416739461273719729718365952104,1388516236492808267406315291435916861315179,2238410805652363463629657446508,85080896313483610685307660605617281135,270827721143586542874302579,28337333651061303842932,18093969492134259008233877681739893,1388519560130853821529954436256943968491638,166173297343346817027320409715485775991,2099788120866915185882015340664,2278040604716254222065347827833,696981374102783355927101626065837685741690,308312391481967185406957691,2228558066273847025726294825087,2545509405499051036976123713665,277154422952952319775224271699651991685,250569863037254002317148130494045100166,277153449228916991009379161167478528140,2387020430027524740010880538765,10385851615280202687426567234558096,2476148492572930182322506864785,3763492480381300674281539541140,24989077562165678022353925388540053,10385831797359241744817104956594327,2387020430027524740010880669848,28337567983399742740634,36601709328421623699612,37192005138780329482398,34535493832798366832799,305890702469599640033040544,95841589409,3109858921414632362678089488546,26043881727984345999176293940336808,27599608148458812938410,3050424501049698372588841572525,2832520458062155433599218325679,26043881727981984815934859117729984,22392978635996709780170508754622658,1125473186273193690495435806302118689965776031868655816,380168002392596665094567311982422365111180523290695890,696981374021624002115848816784934402693332,31878856388623303710936,2307797108824745428883355670746,295011108088942715088804060,275661947511497510402857181,85080734133499023252970383310096603359,2436553755900015486630301374688,27585275530803593029029814809532642,17039685887048791119097532441885587752400951525,10527198674531214393303075939784942072429746412,18661936408756235285416537702996205,295012731672674566862412014,270826244232986211777190131,295010370201160965587343604,1328615238961551985239942905657546675788032,1285058431381396638246241118079570639788295,85080409585200949090504828480282990864,2297893588806168727225953851665,144902403789428975968465208993814092072,15173045020098098819350955460073771,36455018197933184129325,285340734711792596531976494,167501795152571698843898967619329726767,2317670401270757264935175788848,34831632655242214119730,277154422952952319775224271699652516169,35126023839124121131341,32764840562511371802962,696982703574217583366856150860193460918611,85080896392775852466423855677552695637,2357267556533577324573147830614,25962752021863400093072131648690519,20690504250582622887026122622179672,46773628212527706754082531005969578700744889145690,2179001774795568621825156585819,20447154954256206821151155791468895,35130401162713955124696289229969760,295010370201167567220513121,276876335278945732292909411,1725642299276078537164299474747181734411302363622470973814403716225382,2476109802076023400422259464551,276876482834883922386098538,3109856503562993133419739552107,28042438110221288937837,1350394638698753890551278301098552587327856,680641837260320210849177688211651086850419,227305653569578170133059956,1328622551013761494998710623256511149447542,272040040677724198036314487,17363723544839014147705009826634104,2357324384901662488107598420345,14929656121781454110424799922887036,31879811277092125317502,373576969978889226459945343,1285060426603059688532028894389884639975808,2476152119645536931389383809409,696982703574168047623575859793126546119043,295009779833293012843764100,33208084954392925542790,37192905966481298561416,209169109619915558012524937,85080734113695610434880810926968805772,85080734133492979066594167933251492242,166172729079313701009882182610144008595,291386101679666079012166037,85080734113695610434880810926969330072,2268172147088005049414071228828,2297859734160186512993977932189,2476177510334664067738701994398,276876482852898333780482463,461828554846816746537982369,24339961226686310250395827815455138,304684728399065841694841252,2270449032992933821782380903406934020233645,2287990063768852693607158782383,29856974723800044570495395517995440,301058541308287839143500210,696981374102704075780334360403826682370483,2515764992124459475738423925172,11329998275099413182272120085067031600506280375,305895130084535885419649466,2099772402617957120832509254076,167500902667128020416826783050263828927,85080734143402544010713867017989528004,273244834714925284021344709,3763492480676610735434146159046,3050356800613450082206221507015,3050424501049698372593137064393,4050661917871631396599383661003,3050424501049698372587767830988,18243686561005654557808087485114705637470837201,1065681701128784267321395332142932783121537472054204888,388084079850297963568536025,85080734004727866412416634278225385947,696981372966780223431342817348940668377565,37193104124837518547423,23041728536384761700718761183353312,20528116209849976313605287501830626,3763492480381408804661920405987,2278081712621339666353735014884,2466267943767591068163997637094,17525824341162468728607610947967465,261155133526676654541412843,222466703393909317098969581,20203587747834056051599560899500526,74445774203715787254945616538280204783,23909772878988867475952,493260478438632557954406898,27599482034482358163955,2416716488878863553430177356277,34241282748907394603511,3763492480676610709049088317944,303470489178692998196304378,3723878399419406515649801624059,696975391846130435672271264922239427549693,2227012519653604516969650643044061765900798,696982703330274003277621201394615630961151]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 15165294728062821214850978238107957988758357900132753636045922117883185728961779372232772910432136735798901212965470533428436678302966589001251717347122918507140820862367341122549843034556997082169798336533736630435000642977476096402709873567079090224463897526855143800553312440577649617915714366105702498476549947641728938724747878571029335272766476744584908599064684802043338140860444189964496000156293966285553068694465560862066156048155306113232877347999977982175699795547420371350936197801633036013795177308587761059762711405430278745498174201979684784679754437104692291754904017837366171120299335874078464589567227126864105235265471939660602220230789556724289826869289479386460009771599382989784273099196792949998098445190285765243795559152734705157639625100158078317264172156962748411176431272458681144566627718671982422468421819841543313673248727665702274224308730822669770153352442630800837620987905467996081530560896742783467549523684247753197537069748790945832252078975005518540638674106534268576749431708213136528712800298158998429623594123567844584513294652322851793302875109894194370150570866409176117902799216890618510499385368448978860192441407805905181824304076046107622336216297932173699451465610493685733173993835485584693917702080883735965747116273491630454159018160199855093221410458541799592209225304701096680268641020710109439568552669793310990840347927200540156984206585960634824612943063354749688234395906695270530859532378727042281475946253878447932940599130801432548481191348474198670196564997508765111549181723710602837563879006677861305604260219719221473479035818889582966284876236244155030971889996599145350789605503410119767892133540470358318616689051230103929302175757850451974658664037093331166148235816682702876244524686137896324234991172432265013737189451547592445621490574445497679589216847694962765725351447698095020383394830465760405039941171679843369073598779762973541784142976643141137811010904573426177145788222899520432584876605915177180266449485750285277579290160885974608895067888707868292304381339844190576831409797040289246931967664384181715864351591312821879072397998659631876123209498623224930760002283194057182766733785422206473088225990838462702419366853361548074802364909567873430244321572453901624344313739644666738879973573477825630394969666980811885156999874088419937853490527067495017790360629289928093520279818379041474278510783760589981929149557983439111141764409299592423567795679973015404338362391930771517073971041377510306050300276255221020123089655307868597288986077603880857190335633952879856296778313013714148007885803977926014387304245105455147100261019164708586661748808292709857082580910633681345773830291679689119948563331751209923434001644509925095848860454579992178467876175076141481902704481412151955388166018940553065836616001297747440427167834076550145871727936274741150890215294855168553566978717883474968681364257489308825609159374484933442615059119485317063830640554571286521016649824979731970424186265114229705316198533387888222656321914368478464967354892090373590987271665962674714051026791347666016831742669024121419911377591976729812031454766030443279902594586334555792079918591909245286240781392356634626526208410819589407951895948531726049322161730911538312449806965463764141345661687604798444135975462178418303232109423021362997935868663063733158261529548240419205571278425836757746646600576329603886311685396587328351830584179977256236939537671053102356883829547546925334307022247352195811011581044575345767422194445089153203728165056496102459918375220492255910134391926964630771024345684452851900599725020594801944387874213251349372121319979305657391840175818396177303735141511545194949857758914579794556)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [85080895838114635599865756829499791872,374183153098463745821511475211967241250153042697918981,301058836456188616423283206,85080896432393560500852723380489984519,30830530401702795198851667574823433,3050435381382074904257051630090,2466267935355065087440246282764,229723357652873638582655507,2515764992124333304572865616404,25962752060549764298615998326020630,305895129976429699126925847,400258473073178,1802636566058884298466207144476,44214974365898902536844484252674918008472383724062,2387032521352242679496432884256,2416735833167915194939288623649,44214974365894249751705042562472903095274088569380,17039446328262478808116511819330506884757199397,3050406367162404153156858976806,1355848464654430051047491001437534964881959,1355848464654430051047195619345174988790312,1339504275433248199851735054784036905622057,1339509593156626763700139595885861079292458,3050387024349290319090063022635,2476167837747515523384649161261,19554233678300153756698561294375470,301058097577522590191426095,2436557382677474330519436204592,479958309151519384916859443,2297892374567020304221400701494,2476149696628070683185024571960,2476169039441184532649277725242,2466271568626570575564973414971,302264220284781517201021500,18662085000253069805364095414377021,25962752079892577412450068075027008,188755243625473333767035448267299756609,272040631477986096472169033,2466258269556552562587142396493,20203389670174215473067801991387729,165508034338014074766343396832508058197,302267762492004611255802454,1941294314267947965133415946840,301057360662648111432374873,17363565088512509717354553282828891,27452033920970023082588,85080490189924980418096507144166087261,1252388663185748384757096466343256909355615,74445774203715786664649797383481399907,16414045439516299805913073099222574590314289768,291385954159734693022898793,3723878398533872664338930375275,459410703171492704633395821,2505882025615091104917002852975,10385831774387289988897715814275696,1328619227943772032709028363749855564864113,19554610058014967402824729802513010,3179184781248305345582339824244,1355848464654271575379649358963465453771384,1328614575402279006253150736233630898264697,478752777568851908727478907,33832128924828120125821589575047804,287758586387072645086878335,20690533973231791058770271480027776,696981374021623979145520266242244528085644,2268149173217337386396398393997,308312391481989175639513742,34481304688683962324103680413309583,253908023169185270478725872963636599441,85080734054245467983759763485796113045,24339961177119318538453712347699863,3723878398533818590357076351644,2179001770811017847711100738210,2198811233275773935481892051619,1208818563975108106430067519261175751776932,924931777783629687219590047155542843048823326352022200,9342475986680641550608521357253290651325848339574100794085,15416473566350498960768513977293546,247857539806734889492552428,27585225980556892053241351174396653,1862054061462415769924861598447,37192960029470452226801,3050406367162404153155515980530,155537363570656988810633606312436112121,2505892904176652344478271347450,36750364191114777008892,281713661888828962607143678,37635645810052944599807,35421856179289668885248,37340443892473248226049,2545486433547042891815905336067,2387032527107626843687949638406,36750039923142027221770,33208084958790971988749,1802636564730628653166572018446,47815762257045511871247,19960278086147424687361585074346768,442483380261466868974721809,459410703171512495842433810,302264220284781502705277715,372357417537512892522470164,291385954105702490733386519,272040041236183747312163608,459410703171527889005484827,513811036672437910421019420,291384329711228145885453087,302264662988605082016062240,264782796915679820830972705,411053227052551430178741028,2268178192159897108293098445605,1267801730861713414372449491750,2337507670653596717376547756839,169496610751428861677513005044418157352,2486073775323033812326495165225,156867484299486894317168105230293474090,3367343204443599790203704843051,10385831803405642486926064345324332,3050430545678742395942117088045,155537931874327154052427142101500369710,165508034338067274143558590414060198703,1267792054142494204109090364210,33832327020622881016240913838644019,10385792185693475230774514389130036,10385831800987052239343518724791093,9087618921352024811390322480585526,1388518230010332960713868449302452222237495,85080896432399606901414714744673573688,10142205168611741242949953351457593,85080896363065285472934564519535352634,85080896432395979681468193672747457339,83086161774936595842370646887915395900,85080734143412215417198796830121139005,696982703574088775940027309298253978147646,277154422972770233947747054236986678079,236630168396478300087043061359214992192,85080409288071160260177547784528468801,169496854308714830139764693340192054082,3179184782133839194694186965831,696982703249649478249851419846930206825288,37045548195469024041802,20203577843105996864890802501655373,16414704305938180427992578409703775868509789012,40642227888119211807465092262225024534404909424744167855148087169782192990,211586961295173613380836192,6866412216730419910959883594036433905282833476157209451364,162184639830035606014420612500206328683,6866124812797386939642697784865587440858235134827657567088,276871612173775768615230322,1034582693024586330408121515502313831865211,164661204052458783786214720251611179876032855066012770888550809835705255631760,1339509593156676298223720826505895191124882,1377589313128603502921948356921031881595804,257528060955965180505430948,422932840595872574499596052033656972789939112284670010168948956088,3773363350105066233696604527545,9317956058758073430759218042018397655946250032988809206720,25962752021863400093065536457972673,319168370589032993079303106,70273840895295811649139022103141742040740876431124619119873148230694849834852779986567016295112121343]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 2314006892717989593456621604850887995302099992937643134108821705798302513482565006903646527052809563009413873648197522473856112014139196504901486299512605398219575778842187432429515336158197186167168345414591825107272947907310504247447990307308261969894050938492844995058685467267418986708993107547109536601781464918890374167845975908334761664481776697817152809381246188566335405046424635203975901396295573699424873964671393486848144953077497245125228880844221570739959765594540912157452899193071913009452400152262682292998797876668892670754975632620618721368382157944587625590191150542763299438560367351109828775063639272033845930606456124788776613789465210800370111532745918756992236089006246472455972089532671957700135384040458297972161736255456105369883253496669265782045974384797866960827216030623273705484186549730887593642711805979139494324660185055303728995080437339874806008872870830511038231998862253983137290333925762983963539109740721377114036036365379950512106751871447653391253906806314391730808254799440517267005963718825003453817407869006887892802261732889738420264464333526666910135732862935166208426606253660245634070458415864470571389956368898716475268348580017090774526950029593247329476670466051465127549300825155900965661193533048918322289942332267781873593084695755016341871634526243737780118013160568790388299297345403128344860944073850647922556530123843954338694953430885671858617174121496499007149381750189572380405686338028796965164756759615943058640157885372328817163034741369396596039348458101469579752728904796326331266798212227132144325320556485285019191148901270842345054626054963554718840197584808686631244295826909178750349676774589743272819906193302480627739196467918454711486682355882878296269125792120531956968922186084136007962341043538165182720367466543950873569675617849610820616019160543875705383874195991167890361833292600663227594078200822815500656282396089293765524674823649243941473754743263088771222558468111586557269691042003453557946831130900395371573546713524935051532669405959606531337924473633333499918635843869385809504648367673768584426354814275660676947769699688041024071705124681405839271198898850011844988550799775886789978599862845764891016674947261818512407245267979756567455098271960191330944873947798868088549482648822927869520063856796066027444109493963330169392144175538186798402576392000040421927561116038692260600923967156089712360069048982182141928698432351333873513032807089402538595158378413044275181276395306056304100781986561172779973417606040337755302434441782353649724071355950174013529418013815306141948134061225757433192927945819008889620298182544948113292748810080541807935819274613788162075618680278478290652299795362862115056477660862109541841138287634171705919758433251277333201129671956097203733517380634545983724611949174805518721443898019401857175594513283805435335332668035455603811618906785708493828926584299551322101256948631766433313476158194568697415833577721999841075643462593194629368142502754661261916188123446637005417213117406741145150329052610706601645172271657048295024226160795660022386375385893051162132188398512266107136998624501499258785562957434025391312923205210747252830166533446531839113702306998760375582180992842348910049677784451154439973499891214100386229541831982645809413412087023084451919406680423758866677877325160255549851016153150914111758585111450347002971877991668616531277483393973898729914485485437331247732662988245715293403104068)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [51628377710590860125849265845325627372093007121745932981640590,152215024054979786428379208037089090961,2436534410725430145565474987410,1677068371670753600593998911891938563759513,2228535090779325331316591238555,165508683404873060615665869155901054364,2387032521352242677289356565917,19067267683341737002122805757287847,1312285673114444129951001444382458701880747,18256317967141796438891469797760429,2505892899010933409718121438638,305886274782577209818127791,20527680413851194181267637582896560,27830995954296304577386899770771350119441968132113657949899316396478078418,2545511825121757872082010807764,310731128600890185191562710,6991300581885548507617334216626989094172018848510272730114295552925949461862561904798796549236084225518116332,1047161831498986877101577241624298947396463410860268052411213517143005441514126715073684086261,3370389946598865317007886696107483877447401050011852367218017436376575]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 317034004683992013681047834576697666671493987784601782779443027578394036545003768880998145985815912864385325867920224585853679031234131127798037891146704880013970517840631777587977495463320040210016309729422544512471249555864236868677192410571786703853953528921397533736178597315487420931954638291388637168842273058820603380683084801647311123456862887855378546883465840446689926560985655555316290652512494594007975088917429647461247387563924381531275081873412576433230205650797053773669922443220420308981060638423610409811159158137920502649471872557407626663238929968994801239711695095038444761859093064002179477912688232223795888655049031057568729546455738768239415579535365509197289867250569931803638071205593856050799650255648397827754139801580696084311390930218229096589018927792629825821058531358945175490271231230491179655897875885544052596024158056473182262628520347485201368127956484105031320789959885335550347148382959196557597028102864276544064661782755947353005383836616683883132778285842442366505394034397213760779642460729604610718793446281614046755543464249331795610529367240168408498388516289918783557893700962486902610824685322854938312581249496999369306162456522564187920470858425064949580858947615281497774214627993178414049242861226164060190709991896292053541979135617106349459014070111904273986035929676487515162129880150896459336976060282870910148171006919899950395605628602927820527998987573072252611854987242504806374100129760483304663686287873225122080954505147697631832449427333770436083745189996224902871671984995576978311276637314455964923303067209854226396808298268981251194956409627564470097048585441617940638291201463709083200564719868664761213055191565646258472733440789365481424994859798821202587309100430373472259811280447723738451894365650389289573763205161244335265347572065490793220373265526013930027135013966444606777871787637006838445273275522328983409406683414980410186601616327473403729604078964062981406832346767232147586579821229454718466792222492597885743561660028799194653542972430008672075363165169835067867329702056056586333195015310296857162799210163183395603005342712984882871452155125606120469236790581222931675335452888671210581304351189958063179801655387332674855754002349983709488309040692329992545728614934225530259673474539212445117049526109798747352660723215234118210910559635420681202070076993527525508613710851093955151141272342786581975147804152183464683751393378415472122215514388006825633048723896014003133605700047767613073173011851788992879596918997977972062140824178396082689165810140652914998926305566601993129659400532687004590905861273891088358873973360841592864671631374732274750547699435656449416602449851667301633919994877858756555654433575530612673961186728198089997727858157525304531956871282171784)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [51627593042941652418195248361254666631202286852658602506985068,2505892904176598281485359750766,165507790483617658663402647245735796335,90988870247249385750206958314161521709146143661680,6302196416374713380946836096114129316186640730226089533126,5709682305685905030615137425024102322459287245,18986494576495033772728140540092116,308313128414886849001103079,9902565447515928530376790360522188811409235690,1274163412085704604047747846878243971604205,1274166735317953341957422286081686828162802,284121477454383237738667781,696982703574088819461061451322748981092120,149553565959754095132009330442404372254,1355827192138223946217201329920690393653039,165507141446517596840714367780948549437,85080896432399606901000376982959824706,45200551973768937238008765621578375970283093857085185967529808,11463955200101893737664967863931144723917184854,8578357881232322301400141169407216200605936217448590897955787426533779437227262347097868107259903]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 2989368466667269339407609000823709652764929829509614756830538908271285854859560354345199181203685076333616110899149154160891422001460812876210785878013011421083243997905244223950275170979540968994818037443798140584116893862339427698770791502292048084026916508636818202116651269230050500338045293216626408818735659404522078281323383332822197416759897524007327181560645497807112720560512232846288389352923965339081933956988041188669261230890380750030096579193638289641441552265925240662986239283512579648194490151749543551353968264746513035372567014143569331129702546064243096009504083728997984330581377663287323912119967390044887656136389561345301314245704456994957464346245332368566167106372287347214027147437064146704939157795416758640568148576030241002136399034696405241119780811038802299056408135320322294901373948313621665083428960785854500039323727127638568915896151631863330007829122078657192150928899149084935720965571671653588402650761499016696704645670076201328239517624962905999976322022729911741139059305732267829284872105073645903460400492476900610506450191024060384433714202353241145656103634809593009578038576469601677389101943388310740561505669919513711677289151433644496275544444932261646879822437744062096848839769252195650925940742829324967843427877139399844828602506803665489236609922039822406904303840597116685722350521938053282167086811548729997691663333868168329008871082346101181609628632167976408008628037863172435720467242865178370592372766375044007302289417851057558476173921141503030763124706282786738579979453615316015312451662213616814066572134527872514695706033258006724065970579241369432011314508816852511114732651057894134103071312521515386756667022492654161865461244408053594905116315735115492273710545668933229335937968322154794523164478507741236487388915708387109558692116996934627243549047931701784609697495624719801036922703696369590863031503811185961183185627030314059391099017419333821393867163782937184808805167848300023789555127059586408197493279600500214400599485191812511714654067723224711948873503967889026781721809799067896052490808673675249865255505672489596245784335170941749168378680290435139692294099061497622191165156039172792544298199658609113417436905809514868335073501937581791347036216433470189122210611145214964697103008391915132004227608511637672817904865912656953930369420364657374075281260842341523459476442680122704954822789098224295480067757370638189303346201708067561529153367100465210546311483947034683021922071969789502730147971448362079960868115817566949602015850969834583036425758233238333956872152962826919127997178016108984100131216456315278662289539011776154905396285199170275395454183250047039337987208953756222207875366940870657495859126253918920999092257306764316422194264970779798293704222169300117013634604362870306109089094475325966717900589936857281312590025770934120522952185717939568542793914375051124199737249671817598348433189940)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [422939871072415858525009302847371366991573493528208094046922219529,19797890041790804217986280237178895,25962752021863695295038106232692752,290170534257403017484083219,379621450422038109479051290,35421207768704862429215,155537363630091408585397917617527398434,372367009952535204732903464,144236167198785152926213627305126469677,2079954478262417324638456094766,3783299521305050719057461846066,2505873560772522018545044496436,3050435381382074904257051107381,3763492480381246611295070232631,2387025266911683102404143882296,165508034357877941549583518699970306106,2179022328010241592019038904379,25962752096817538851017276697387068,3050424501787622185336264335422,10705577402895227051768684609425225842033369153,1355837825962190206199009939042497847828546,270830672550512580965900355,291385954105731089848115270,5709682301697571530745411503067556399972753485,696982702843971547809843369277776825294928,696982703574168062137769316963768482570321,85080734143406172115689785660422922324,85080896432393562271902303833058975831,85078462147038648756967722251363065946,227305653569578170133160027,461842574390338157274931292,1822452069906255648387078725726,225993748123297664182642430146966757471,10385851605610567035968202602881121,11107034378591972055268021117626643245623353444,275660766541468859902042217,232510008790227635717285853250169525292021266386980377410655584804327335665771,483584496656866072398340204,2981114375553048459934852587629,3842681952546502449131768651886,85080896392756504340539633194451148924,305895130102515090966093952,35049271596843900369657933114122370,20527908196028086056361049107079299,3763492480381390772662366019716,162184639830051325739460424228714717317,28558900526089675518206931089727623,224883374315408254658486408,11107110618461406980922778351016052035765870731,265991427082939928335196302,2387020430027470696815352225935,461828554846766162560098449,1747775317402283200554601264791981019766934,3723878398533872686337485447322,3109815400085126236027799543963,3109815400085126236027799642268,3050387024349236269293706846366,3783299521305122741461758976160,295010370147117773816504483,9220037974896929349874073808714305998452962096979770482852,990970050079479301606182272353051282120869,3892303515982011415768521121958,3852689434724879246971749146791,3971531678496275753362065072296,4011145759753407922158837047465,4040856328371111521696307945642,3922014084599715015305992020139,3971531686171130226301956989100,3852689442399733719911641063597,3892303523656865888708413038766,4050759841010540090955609022639,3931917597239143584565293097136,544800681519025995141676265387309149722155463737548978,18243686604871395363286530539244170796186411188,990972708859989429932058085208844562210997,33183824674380810056619835095457974,544798489266537324369320572927559814167829620784767161,4463001198154566819285329677189106560104405022890050855100,120968835235348696459057832810140606653,990972709833663945243910389796644459847870,3922014087108256032145767342271,6302379016024441415971933690426565658998117510569962938560,37340209683285479628995,28558900526089675608294316799992005,8118162779814186455793959035149340271391744199,302266581756288501005000904,2297829509096108651813865267408,85080896392745624008163101531878465748,28558900526089675608296524681814230,8118130106725354925127406955185882530178080983,25962752096824622490822376517247193,1263281024756160344089228551389785028763866,32765309057824266592476,253900693147267739824005341,2228553225847157128277437030623,14273522395462211485669542161079667218156364003,1383056430633753804628823930685582946803941,220045751854805405780189414,290169057761098659410780391,1355839819641795859770594432198291574431985,232140618005247701120884978,2416724952245188803124070228211,305892768649057676887269622,7871441898934947072846306524219684674194391566415284084991,32210268956585868438139043085230340,23041778053986333115929757148324101,162184315222353895374032518914072781062,1312287666956180285571575074831736946499855,220050178208687570913272080,365111831775401148487541010,29856974723800339790458168908751123,31879288760580645822741,3464723423825230713036876208925666238962877527885327478302909791740182,220046931581717402550444311,296219591114641966700994841,2525669716493504679048043241761,268409573870074366037434658,93181256578523579933865565909221646963705143566628,31436620943808122167590,299840462894860618373439783,1208826539343171935518875293334841816457513,1176138163821693150314909215329537826169130,1388499616274617169909220268541880575926580,9024387426292149115675112204876121785485342576423749034294,990958084430933000004920354158941499957562,66504034169966748170186264200674996854046217937211,696981374102753636903678039636835883819324,1822452069758609631605758140733,156867484309427893250410680781767385406,25962752060549764262578406019604799,33059303885337755951426,696981374021653717518250292483452143018309,1034579368331855534931004816516127762620746,20203726354804133578029102169530710,2466234086612545340366073209175,20852832871399801869550632661983578,990962072114920357170981108706130452947292,1176142151667820928767489943151653846983005,85080896432389935052370160109292626272,30830530399284500387288126004830561,10437957562171061601983146912015370733758390627,156199705740590132847743722048825991524,20203617472902108736125902931042663,2139382854588404916952391393644,259945322245334287285592429,30992789678531565876379096182628718,1252388663348235449807536015279757454942576,760343313363837546927485046083650019454159522977489267,1802640193869360825875165815156,3783299521305122723869572931960,139218781199998666204364634943507388860629688000895,696982703574217560394166525173456816284045,7552682823876991339307435517582041124201553620407542817170,4463001200347533046147302429407809510838138524631730168214,3763492480381156550302202995098,36560979437936129340387350537876065117849158392203407818432929,224884112257237610619806115,544801048009635945266296415530800919416001577184338351,168830130385578095583128282743346766259,700479474477509317783109136423760616354662512311607736,92084595099970207634787649068004009017819082203577,264782354049671669689229754,37635303532075701674429,1802651075234881130853891252670,2228560475712671958115046334911,2297829508800906703436299936192,90989360950756039355745661524150632716525987635649,921958352702414641652853530386900663988779416866202050,36750166096499361030595,276877220524476501689409988,19148862829527208778926990093394373,272040041650622666780877254,308307963849053923833487815,308310325320560923475386824,305891440447448977056440777,305890112173789270858408394,301054999191141112865399243,10385851597145725205498555395973580,155537525889368237651187343410916434381,1822467788303400159957789876686,165508683404831952562592046547405054415,170826001046115568353288879956286972368,422933242207778015513729257485530669542616712288729188581298315729,10385802025136883935279261779665362,85080896402689043596968004551437165011,10142205125085246017967721440158164,10385851615280202633383372511420885,85080896432383883781741606107673010646,2227012525008566701502723564333338594582999,1225164083154412862107658979291574107316698,1208809258729971744430760542055930711974363,1355827191975905247057176412669874427077084,10385851542738455350496855082738141,1355841817297328231272485987768518452126174,85080896432375420562882314982115385823,112909119652045889599404844442138213253940724834786,10928541306047266714403544100006411885645439459,1125538956567629840862081729957992614000231797861065188,10127874032293447651415309533070390221574330513731504710143]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 14308874886537212669809947254248481514955554428509368449624510790506026513363498835586297950736714443708215824955341933630220251742955023723282522600049916337983725387145097656129518401828088962649488988568741256831436790652718044537553440019385299465622006972203046914266629233523241179490426209269196190243423166493552624358242218211737066428452431263826881071438097962140719380452753975552046475363192528136088416415885095403914583174224639363527334814245066422342263464553764592118175104821696106960771153717137327685421648243169145042442090245739391999432139619424553263904279176787486251167729776391099571790657474668207538072183905528594043381629363441301305569809112778645233034436845806809798927499079852175340225395810846767206327269769485237413055690612617701328654597533204252123598716763441980666199324069333868784387657577206210410641442226438519684752681643497980779613555365598255019606835012804006584493974666616902263215443479193522805755902701403334770650143384246215239270738483359089173757163350271054353034262021744501124261204264197006399096592908114792660344703414778153309558563417022450314796793075393525678202211220403007670530323082925374195135587281339057688161756128611555304399518027388538909236205932435258350205907126335519997945534049234643253063705073634405308494058985947282915662561254404363895419935633576901471628510207496679507096927387373214861196068993121028717854093513366337990895194058694054958674340610828797098059201215730229071724890841124958111143147921312534816174276181046225237771041246598447984468922357773481245024718264642196838200992930874690980305791421526897538611343291796775943878604507514170475491558897667648197546207112995338749114865838392698164135105386234711816014025158158116680689770778224507849726186653810214653458181709223102301632664482904152040714188867420190980470819537297613325770300090753993941933604062855751388474920868594640143315640468635279711906455117784470289209175026185249240479928652314623013476211263413385752292942627034498539777918913999932880719061746443392631956759547625146699548706983340706365096475949823766466560576754164272788045766479703677373866722080452238119851854893207923611483656233820485321468024333642536772616481912485791689998859227124277207704529241481422141084540310542830350467429903725781906897139857593260837937515440505900059785325994839795617021521045385107928906479309534660099858686877763103222555690213473562421615903805628160793089358278072759762712445176263527470816058280987739943911357150146264420707755000848343542932605730146648828150219888574907888465883390299049036960114928252041472861754857996211728298001507609971876368302025946570278873246073676631713040113662901361280425250910787251140505555923946884952172251386841315082647815388189572117355066599034464102180601313138211568850648667000491350033896814709797111023504509183662515035079156981998397929721966127405426300015716648427828856126840676732347615810013350007390692958489770367621183160683896176011589325116905769047175179498085723481278793892495228721785243993230070380399849882644386309036725805447126934360387231186333424506553201404123467084563178862323367011217620507936064117592084062161702055595183065097761170693210959393155806149699345565224800745073914451144516532338910806019527402225037111216775700946231080034150091017144008819903225964268804910197748926032461390607089393492062893211306312361416632462626805001744583103403349895868203818312035725177958143035999837013173855566951192468366665775361346394557362338171271034775000262390817745288146459321365435676278158276350227795070169575452714459241778333828579384719528752503200986762627483161339030418526023493901782526121324583394268516505108801194124244819632663711845449776)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1267804151664939788412453528070,2525696318617334709435624006153,2466261898843615305824466575883,11240925980013502703291756360559001673199821329,10385851610443909221257278637023764,10385851610442581055683971548979733,10437957562171061601981937691192007894748570135,112543744204588244872168101396398259270013742686745,3464669120166117485125152070077799635955057763082471753240433493189149,232140618563694054914826786,11107034378591972055268021117698711834777559587,20203577850363389209749064449303076,2416720116099134412842527728165,1383055099052919267855436436452613795815976,90989360999756700192360800262876576186700610085417,11329998279751711167536250749314951303258645034,2003742101964821518720539927183179109835317,8117961315370084321167386632493252179585606199,11463966107086838174090522031710536336195494456,298637885547795384210629178,990962074630137246236253251034573313352251,664559417718400116904120838641510020247820094964179517,2047303561842684755108614097231221586862656,2525669720921750189604904673857,2060145019782139935793348878914,1267801731894731082500184089157,212694653870100603540992906598626632262,18012661620577288440231805022020167,253902021312841046911722057,165506736105343116030781488231771480650,8118086553241899840730060880008655375679300171,10385792121617012428144619381629517,249905248999749882155722799963804705358,137394891865125884497274740730019851660523482161743,3109852884902137712962876285520,2179039251643550627919248892497,299841940742071140746961491,79294939099386857873092060593535650813823313191508,1742369351605674925710474821105659476976213,3723878398533872721526152503895,14766604454508719723234773482742361,295011107998866309462499930,286547594045669227934458459,20852545594347693079003287133987422,1246916896141268157755919771823932423479907,308310325320560923475485287,169495150051469669395343962523070800497,208704374031399218163584899127166018209,90989450186435845987719400252851952122480102679211,11463938877185756798103042928285936856239645366,991017905695257708567525193152449025057503,422942281479482247010154952401617222974058752137288479699465839329,159522126811748659098829404485979644645,2515784337299044711245301883622,11107110618461406951252111960214208200952193767,11107099725436439614746487136127689676589572847,10884075938569591672701148193480755394150867696,251482546468226288100483826,6228762358285271203919090489481003684811703141075091399412,166173459780896683451999504693614682869,30911660040108546434440618560201464,3367348036162021218834153349881,88066045449331888568104235682473325087590607921920,2139420334092844190245998306055,147559724025512351499067132704340124425,2297893584083135722607916262155,1208826541371472343602591231437376753705740,167502768866715606147261295601824965389,33797804220431612355342,162184396292547005003092458127895503631,10214906550055105641757138561948351749762523921,422945295886136763443848643683869918672826948645977720826057401116,422945295886124789724525281420084707507967459576851061389970023223,422945295886124789724525265084537090921200692716542245962570441618,6302376025793741713870649919533574630758868460649624019881,4715997638236838935254749775621631482192769533469601751193308294903101527312545704438523650434382120770511871]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1497997334363087539187720354496165642438938658684560448671583515270336263402130360799967158362518246090599048371390871141977351595913144024581144150137282419413002653061788332302576956279354050981558661555681138221481103075714035154832722840427618928181457038759869728438618121554287544261657854699342220662249043913675165529222604577514233737906507658172792692115286424983876580239644091405094056518827702009288478937573852196021038193221402818567080524431165146785231926437358558263173788188957512795633957554815917624450660114886663585896125656175453544544863134678371632063587736571567306573764712154388422328029441450433359427305218274440697604787762328960077025410383380689899242160174324279514789312323875692457362047601496346286559335800592005509566047680565157909174820717027964284785185597809237494626418084879665811112415968357999274654983228504349822642674326946815664198779010981378323417207770521592185991624907792638984031657353399890487039867078036500346986856422356669531951491508769544410535153717510030222596960455685328014629923231312755875214176082255901792978447090130360770353972035376502530072945524726405249484727116284362870132147461392418380813040029256956850113703476845123334688414379339392931847770815539076910858010733405131983849989286722108946835572530216822775922926184658330252118224088411009636339516786768097976433392223212453446287387062308756749279484381711046241028774720050231215844117252095041741836283995073181650689593620217030663002175566437414592905560116504087229718217185294449899105888255081885541937173006872371517716766863519063148693696192833074136246004170578123133031324333567450901238598936805818360967641425019701149982475241203854539211920597508916761655043197873308298840961401435473359907221959291736233908417640517995489445967536787252102555400908574369082986787127743116769038626127476161291978023530641456951377068899039054811320297153568852584148020297601629005541415955171421994376060218089405519097898420946878260098875604837927624903328481272280424729008387223258121029367694913225647725291308318981505738541924054374777503359021974170315407068198560519301436203986817036394817002027095201393598969281502004558023766918587960060802316226966226354887468561871170152718263245794653241964279303284020728639850869415181780104131547519664773034703353357277949988503533688695429453289147781944522035364020031898622807658822489295240276843837676371855949646731486905020884364508286294148859084867512192537112332503239293945880468381169294720557858095538609100660493643889389412311073881016500550291508650929828830039306615716709750178490656589757903731374330585478722852336664335284747408480439624945077964002259003287317663840154261466528183669445057257757819056946117040919186353386066819216579320674911940636833734482007298619865147077309729401347576359188911671680031900728480799566490813513792057366747016678792054596005748346983057316655058236945292079575168609940853442010276738264224099382762340735713283978488370062783812621636199529932198047049306580129983023270031561960057889634131194120796321524714778826096135259520)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [50021635819776617033097211848646573645151317035540495139021854,51628696469663360230731805713088039913825531230723453262144624,232141208859506613449041010,15497622991251338601646828288124019,92815345869614392789193015986718584400389024195701,1383073043468622904102542397448981231379580,90989450219106941139921713008859161571034369041533,9902565447516902105846016080730133218926994562,34683698350915504448643,159522451409586090775132924699810899076,11107099729425665065231115085930628228119733382,92815345869614392789351471102526271687347503047816,10036511498106285177665822260178666558620116123,1263270388335728684155163454773026677793948,1263270388335728684155163400729831149347997,1709706232390305588549375612371449725494431,1045468401314571166323077294976590086055074,89892967113843396183734525839626803399043122406563,736403186596605101537315623704444768894559542188909732,90989093341833595570523435993649781287095954515109,90989450219102949561275941329747595485970001765556,5885465386505172166768772782547156728309901110042342597820,6253318205167535530119271510226194215672428910383604638914,2109692848188682590625582425284,745384844596557267524417969901035732245173690882008265,81756933848534357692519516704634184909,11107034379256586053168942863161577467822154959,280497946838704292802864337,3437802979713975261654830662086188800694799159806666279664005414298853,3464767863899232366129450059752297130756109723343216913563190076056813,232515751177999419945849849395099459663311673630799100122024532669680393135425,898034304638780221797370133065897557430649368427701575,699375997816415603402307702399172805702573614374407081877303403850,20203617472902108736101708306523527,745362920153909981703884236247270952923494839167427977,11107028934738715318153528334719623104713926027,1904769039061207797112314700361324785809120768746155489460515902098991947961345460,15603867967989414233495934099843149704798875253373391033405673731013054412120671921609,6228732423076780213661343595863687373624465989679275779555,92674300910130404436190384389847448315629999880801022773657191559520500230093642002063958952153725871257668417190732929520521032321613309439]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1187589575033749204015189887750424413658202342016431091167672193089146690732804560350570831609421758355918622678562341429080983181134329121944310349511360964894518710810707688311975552503878078213612717559684913096403758242690871644981071504267169350593044390832637387048013080649305495875917534802771790202526759990556511279972427208174990443844200114821709380175914316043937432407019597167308561887761138851744440266687844777495623239605441296374585842921045415317024542992228573175694359733312165855424822336721762999889229985433493031204846145937364635615418779829988073248625078605666563544474438536172560737611235136316170457708296176266802877053586870346066865547229531153939240837492160020070458504755635105576890203547624648291232861189721642181842540954381897891978877013054992584179468974335491598676370473148174731528118340879143652588644668142345084884163373983366498340318819139230622483084900468152849661465120632422801349298323026467774493842340248101908675286709658629769931965444276906427640849777303528087691403462826695737857849415857017151325133959672554660457447771735946312917036545254218626667162846683239835275115240482966044186984285265995964476854658484375571742524675621851206207618799077969982384711835230933754480194045056310850266538052953140157287004063826971342610924545592409742034356257293263526431882895667967537073234761919163029103456148720306704595978244956025134163229019407621071541040340418053527539656670130380964640437613054955942647165357333478572532248158613841906629085413375346007929719227658290320737372117454166500171379356803716373399689909231760653526803558055467085431168232371105689476385248008958493164236151128739195047128427363674355086458738119201163991329682196940589387778542705976067995427180563632378572993641865087714779769864990857323412501577694077172737552333661036714270188133524390821299175037724051113751632138539691400390685936829418478304945470065837219015723895844143014237844888533373620034766316107345247416205778225065989302513662105328553800766274560400380866354550721719482963537260981065204068007588874963258513593736723534800816084053730758038290351869550799417114505825039968683459181473543499605102254253188409830636396932172387779263803469856552530982590525888434918934930388950105249532807707241556346603327357789354742589649693231983216766657398345299514960077671153107227481382885656000251247090894564751145339038759188996695378947396356529807241825433419634651973564906230573713540845477382830012125634963080249686686080510049451220886427989912321123851491255108934849881449986640187666147038252661769031017941168137870111293580011953254088348479605865934344268429838994702763625758757783539029844142099137881938051109551266322627105162391042848555520355105777167445167694669516689905513788986894391256764777622451624634062940758535552917107353175468706197811921660209184565287370850512788639213880357657546313)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [11107034359318003797696044744669168964940277284,90988870247249385750206958314161521713544458610213,46773628212527709188357971511901787840576546809382,1306833179470006963040890632664595327297063,2139382855178826843498389612075,11107083379917422668306472663285433012733028058,68698784565354902939272745015579827634050846303966,763346700789833392720195427015462016892772263749429032,92084595040058576360625357823364403740504841987885,165508033872532901596220378094083680048,1355847133884495709248352194262714831021876,921982837806002863353958835895134887064727369961580341,50021832116889166570313841327501305201237730459997316670170937,3464754688411819815949484454858342807488121013352477300691033950267214,27499792955188708575915603871744548435657612525846813575736831178507200342,1904773562079697050664228552547619241685240230237487977105666950538825999462967196,745385208276924845571796764486723145314493366670141364,1904773562079697050665232937883097350435419559071192951766554888955124253948389308,90986684589101004664257955123956628628072493164497,7725206688777445678801331445340921234633680848944112710717915414278310223196561530158364624837473896320215039]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 10201881801155407374401885437038437046953484124633358504465155803904192550734907031622098722528770195717902281634486412384695782363059959218183636014047205582977445755254029216985856616937220275933844007939392649568323839392637464497168012887396593879902752821032946791149576668552477628395377834373137113663791930536888699430202021128304907362675430040047905946589162066763535189359400935519727791823185223950881179883613245058607721753195700300690945447901438382545469594353094900614476995769265763656637110974447709555691067150087071319675573338569217695770459113932990099487915527983847032301192238552277169788131547254709344401862407678990756432274665477373475880920995160791066349564718513928194957075486958243883964334241180299576590296898801780488558019725759303378309463906849997079070327738286836251510512026400593715556882007644287539978756256699955525617351528162556258552874144540699273949507118664021923740691914585035200048671114732555824038036124421893593749816635938624303531597909096465922488139647291967085303508025660602088205531583782210286385683795696840691995421146466090508817351062798697635520094111537868772096822585587671335986798489341462187041887189468027755027775542985331784470212367790520551297115404155170334281646907588593847638288974701783649106145366006046250173805806374505015172609003968527422046648875114461890637947967051511701526670331305900037401043489763705352075060065135726407009704012326821842681622719847591744964613539471661029842789244710391964185545505484809399505719048084621140343163184960670726665999029015066296792110767518749504790285411939568662708881801299647770640471245824843902479434988193271711344834037059839879591257439247022368092319107881935866714421813191709547559351993818344966616561203738478809620529242950534396545634840030501417892806548756021318764840322291254468533153014925345329798383958221597901319790923180623145137433165882814447751384284637002594042294878434853231828615516191909070670053014388601664888287819618780881932744038635444067634474467243658031585531392338953764541543820756558171523444478402249751091596275018073171261966173698567185539896995140960665148628054327894980816681468535821994318785025375319571933044572101689302713985556548262035365729500062069142166442187567189761406416540240498953587632294031407126637867619764219175905890979027500646958679405768982600721446132160579472786153803644155787783972974767698714337207910335689566442985929815735410948308118364505135563342393482767177447917433297600293265491481448111102590592271266126797067410489203665922038654610146434932559879418664630425430923554542242995134617553586904145996768025334195495971273543006556879093022657311324615874095299700641380393344774133973399053771765386526607789965409294995221574521849573347265919313845509432884450269768711175472947279171136)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [28052054048518967709894568895894506781325362852236370677792404207950309393,36158483019121455376503,270826244305052601908144338,696981373615975810048128034555024592480468,36159672096968040818902,11107099725436683003661732284338326161436911831,51627593042941652016727389608996100001939881740961224909400280,2525695110135119783458046683354,20203617475326897377987168162228447,93912587309132961017588138003858495418781746800865,2416730996874286876269943761122,85080896363065285325252525538802051344,1023691662386278851980721004424172527855972,3464762925576479892810505930271097980203590005496161963309674800621990,6302379023331726573396391979170223016281187731360945220018,3464762915934729027613295050512147155455688648699691046779866112600513,27452034198080778840515,38633471000426479609859701239811703602200538248507827479363036079660433850424586924648235694387925612670674151935]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 3111978917134487926072471656356226710492976578954213087666760091841886803539278025642975268472259778959067956536041531314662202897803432006397494070137374261174889762607416289263747508283583127704532122966721679115769331410531324702924964270389690469736920785051413514083486650699690142745607234486175525605139498522815540151800924147070857959957701516873024010950348776538192318659666316254588586471942010743219658123747793758391367349754882930705394919088593230970915421168558453941191530726816802015834180963800231326975583124884969386852952763387173598654571510487329563342035596653705760960092903669066339334932103798626473040963819423304030297534647195207065384431668142055194115143875120619101799968788995133686324775034729645780896283615832530610388678141305285305588640822641470920614932150117396145334397646946147940914272694350977279125515006619769841129136418066306529124472368912520701137384796965257370016918522528406388690577107362701391373290391687787423139784550187496603732641180321880333182960683548729076991866758191037094983819776276552067804176761065907240981928453428046828604371106924761363064586230068272875956820600338855272029078653153360139434277213495830972768408685380452825588943578212767822717186557899021385185697302684144565332444579016224359808937953084473213492821110364918087336388780974248107867875787884082366877529608465699884227866558704593343913793173157338697039803633345844550216805786172944640281937820699721300628380118183189030224564618554084447892408266322561778339039431769512822744925962903448286060903665275699777420382978501220289521548095697431759035798048326758427708088475040236822056401004681830003204479207949142706574445531980511752388576435789286143105538316026569258830870388563950200599508134210438897107198566883284894632543559528149134213311853871637204651365205567223409413743652494517495627998378271153452806962101494179295559908686168421638730518547662391618050613348230880889705257715914363143021014325889012273013578194132398952945032306188956175464146394726492208406452931414089507313714852445200319846415304478273304212792895313665214701210247625244688427157022194210003836761992560144099108371236414197794299621468134436272004674922399117204601404152484652506165302979975619671942576947372445731842532858286554135493628170649348412429439475384480977665324977471186983496300095707163111643862494959051856171492287137510197929116489030508184178777124780168108835144576138303436307762628497201820225247326968479506533939893698699136624784439607528160339709358941907508444410984619987052107355785973696429541954058300815467294162921573763385554533053848491990604969046631883980347624841671829800217752884679081522012133869537866542779939387026879493978225423926878059428674364933349487742965510414426185985720736947135460614088916477904897965739329007167432084721719938113665741431006457873747478588162397)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [4715999877981747999250451811500452099877995390017646769133075566043228631001071249949516544594461771252509184,11329998275099413182293880749820101524062939688,2416739461273719729719708133929,92448364659620072865129011107736411034116637272621,29856974723800339592255804840258094,3783299521305122776650426034736,1306838495002627783661404677102453683694131,12133042793893494673844923473066356216504134197,1328614575402279012297779834240805805697590,20852704053090277468278676482861624,6302196416374713380948167676879406728482969148837485357626,302266581756288502347180603,1904765419122855877683327597801305942816594822252257656072599996535171640915667520,28041933645486076701250,14118260696385844297372518647474755,232515309951520492881265575903479729347728860138215045906414342528012339391254,2525627403647438611418224438039,93912587238314348369050119184616705721865468586776,3464772799810302521233491729614165392732625693961610519005520404884394,422945294488327205969576097843575708166403333189123026468117687213,422933242305863718266729698462446489327989889316101459129851456431,2139382854588531024339027536816,1241493646080764595533048503130544547867570,2139382855178916906694038694856,232516635369977502902263692639601781429174287371585506348453425498019897551817,15300363011576571460661368902756537256801387985786362031446457215843174892513959554009,1399406600569382589092942210967993635777501,748378731548112407474945139406019847091469864691968992,6302385010740923362010471881031869465789618402437970570214,3464772801015628707966069193267829070962954643641872629361007673420799]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 3098992613001027343524752588885932958505142311804821800713314585880929598630595217924784830404235661782796995341030695151970238098465762732368431767237152372285702137836771089540449049241257471401661264979586852754236207489825062077536667716605337852464625227973403731985973267123970117783169411792991340687307659065785251366280458304560837074141118324901358331070137547346749877497300098089181353517774843138928995269694721597099238403491690542913481213035837227553123181314085310788683681491547178391575541482154340104194895481457307186518457800115943483052799285500031912298918930636989971009164530409526194983229752320813096043888972248308636142393382610605091379304945930479533935937186759364664685361800477183463806695649101766609695059763586449215421282979463396252971472166152789051543075057225306311878180208723208871823531166193493194443115645005924618018777260947897407205816711700745060148916815974791413953691651877792428671809261346970913780761948445264996841524400561916706870490669602467940188269495283382702840461671365665686228047048010825978944334380115847826563785970988811131085198732682244433286383866432465668661234779635866742347652037254338009485634042741159485752327325860723781998674122733812777280145348569028507974943496048837904156556885912591863976318796986869680153895104376877758608239303761134312481546709189557612406699009561074434842789552422652045563202079924004186513703513893561566639232021412022407182606949259107587261711612436598930456009998077523843653207413735224394476888320103521902426086855014095046509312337428109877975823811441795351242171306541996445482384285111206905374552301971250406922755209920954552310964139228291435066808710418685147764190044185003674704564652502550143118238347054655943266542576523235264740794344953964319870476896262375091798933790540285399044619640411235589575509240078760453016525519418436832810161646269094751946276791121809793041456429152418206073246922982573868886014382690845620286063731764816283093579020146299650390124659948612969497722687157849658454080917422707833049988388478434024524689067053852817532356532785592048827757015456246981153385378308095096535371788161808180084679768189040331994229500389053691996898829545275276290550674175179916339420189633860774156942480182087190976029811645237405261770603799834956681352951562971946334093327429522361134681748701981535749715047502362330708057708188008067638809897395543394824332893709997037004237463785295280281970953487033812995468919305401549433648583937716788129655706711839063242753759992695863762350769308032284771008253061044039251004775639874148175655277133808270960379301810310872955280624069789212463842776096591491765200578864896052117825206353730415899771325631636516174783952477052817634510189559243881952256565341635982637264476972927029135115414070114237431827629676269866001851725988783282955409382911680677173494716011897947088)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [11107099725436682983847438101052747555979078748,6253327191578092208843139051260037557660432404233399774333,1355847134452383363856415572455048554949759,11463955216056524404953447921250917141365697749,28383378341061706897248985917920139330628155590138364996840090375208316342,3235509571888129253463284735671981929706863410865894529683157868162489,10348787244496317411541712676710126362160836027,154872587333292324880701261877149904317,375213409325339055020107567999093872875941528807365508940032290241,127827554267770184336330835151157395735101782860535404203039712983142984534885459012365802,10170315948693623616127962276869333773693267436,297431911531520328364928493,232515309951520492881265575903479729347728860138215009638639754084739051695604,232516635248637996845201793674456687365480423758314569999986156082725442039286,4716002118546809347708906778859348845455063987353568185712542451033516432254784292612260464930157767892282879]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 658106340797661825641223815402780266393094405621196874521898972604668365690361369183334639083358241683455110073816669955833308540953899985410624859378396579530573816095263105263995978237968268367984126821057241670681099645243695806541034751869426217479635786321098629817349823866278881197573600907004914435826268489837191528351542994165182746332406915656382172018310885656538678983779518228467324294414259987617618324917559458909590399632570298977585424536188156656121980079874431382803777013313599556764854440969874313125270916597836792343094683900423710962650646014308821521761585259254849577287276044858407829499696440974089777100411118894436406201738264855881649027562307934203660225139552579433790364881384085117784892608726134456704534668254477474461214753966894658820996248108384315264102047128976304230421648470782326927402842327491348977492131405996482317816530021113214396801764540934034073667317367618057057897116609748574253042330891288354957039756450039153202417979938901249441963093618585435430764310706367684987831081505729641443680209510022850332322999453051977449233891595079937157254568867733020938247013811553596268219948508920572224280304137978614282520941258797871272187213631618043935008749380501105224917579131507792522188697800829578945469698781832756659678478356128897152498489677088601160055472072699732357360661561734945147171429058241071587360078362872490369542321818243786390119236126852046205017473229708200064993841743716281071590417185334188824006424835336216998383043227208682618250730368729899177837323973292748144747119145776965975296118526739386442239155060067314534958973303176499741734343193047386471520419159151125131174683582613687000430174473994889107159511779239247148823522950621219954618435717823478665829098155920538438731399656977431332623611754592489197472590086356774451000366251066921399128117519797241255154310910698042164213776190423404849481378002842660383583385995656656770442076682258176080864950458813150365007064507151130273255964923713722547627861786334877179057240980115105474979887632617648925158958989841506461441932164933772771521417361731306390062681155058438080546943705669985363249225387152995179462008790119718037583478848460498398224245859177935885910601943356947859853077630076730304808278035614239100509502556776512854959356756001511369243580775441181680262860492609318205182979384049286670755489997847340509329248395560531153280111820700651933230423552102193354999116937139816505471279111436636179874822340859704595096246775627989817391636938192380383164805719670941347558208543355114734689962145344040884922179383756095247481125283425332146359969437070893301273252546442556822847858192880687225109123076551785432734734094470906881001091378126543070481138110925154931996520926868437209930589802913762698919189021647109769011860832241542763738957747160089445008336)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [3464767863899134142727666008771071815294056823095823151895294659276600,1904778989392222257862884752634801745494024468170480751065775652840594582164385610,20690256603330464529974014958874445,664559417718400116904688765918662706903161573287341950,10617847534564034356224082840089667346605843635328337227649,308310177638429583765122963,127827554267762041821578884074041993388881796427471199501787286477062669388608252381769668,1822441189426305164134024753094,924972702818128767241347941677667420393590593225666514,93181970294936043341008060450935683013611611107284,252572792154628343302864028767654162390,127827554267762041821093591869595039734048465519300292641780739330627901721679773436227573,3464767862090936524077840281238624724571298416107338386674373717405686,230705175147184383034243161881618288290679146112034852727743469111170142253053,152211372785458755647470032860158308351]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 34350957581983250374109544931131811841670010246045121692005661394807167132365305861452297466325632181317549854736603954290507667510955035944392168866076157925228621060609585414532690454723725818018519328490914380221367198579965030113250400362893456250747278282540045227795040232501722705910641316282110098697232453314258553447188942761317399366200614113482788273948503942192116999755944670319630143251976174274825088487977356229699776704140922467972969603851229819030122069601315705488825824062971465601200897798285950245308676193211193252224044940505608677808608057114615460310727463605426674067672852715483457276164316016133024468790187544743751189873070764162250138370257785614814889334203574112606844999461695693442151421211060806640782742292369278294991953964865438105100936053809399782459453440840798277697879702984611067934749519249151128568081101492769355256872880954699608681217476995121427934143918535840154999538250096725044030109405973771475164417940889554948346467716974314373634353205816973788394191773839729714955017729164013351166480785056651575647686279325388240950668562572350318538281125778808860624930641313760132302569021668854263816123201878959059788346872968257968840223208362770739540891442216823482710316290277482883257304787180304188163690596632374166662671796499138035369713092739092771045190382627963404812306505679195350529487375229575477654032961139163886352807110540337436223291964550846225619457916709535644529540216288147239131799655439548618750448648715754157687567472659999010615470262694855699118368960389494746637761137997666041693837036158750968718557008749883302513505412824443618159914631339774707017548592347700490408151933266198332369991348183332082108363799022972974731604624707180607422423739094807268686473246194556800000162175994781728270830452743066921346661825959290038338162564065473905082363033607287629452557611550218626066552217976934122908587714422432344280343953712419850152892111451186778194728043645030882374733947824435554058446736941634047105486334173039494053895151450720701333571740973552754917897938011387436998061243473259136947063926570718910291724946126260906147244968507066085879006946192044187535737676719886016422412620100287013868517718681384756604945721326863968481073410135502955193404660297121892535462156138503433154037080331636629018045362607404778228257343457894795522311365684575373190052323890494289098195626198013915847349504648379388296499012090795911028965141017450624163560100907633717720721941198230244913527130628611369480461027341446458682400087988534931136194179472278869141857135642185070076345635482259587938833854782295411446984814142478912399058175942279997588846833587356404861859084225907205026982573103907288150489320446559165954001524740353018891273642649865528698901208400357924413419357631376466589858099723502452127879748776442235377381381103988291529128726725701636080412)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [9902565450840621132415622616443195191436456092,308310472894504720279777492,69429446126588399961401384721967980087733378560291,20447115340175244891023092877504901,169495231408926528963781417668278169992,93181881059278170917709616169837499280475048063372,232516966694242068849855283780322711329916030422606860036639918815933243863509,2352196562604142760249000951172581199393258,3464767862090936524077840281238624724571298416107338386674373717406187,127827554267762041821538444154643869195788744447447781649516887891037562806674409412375039]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 990898575328104441810452793272512973134199942141831275427515209995917928056480936436520739103669640725609026564888380315065461283803208613312477704988920694916886949491716352590046872389503500263063922917301453583715807143136384141756433348849874824049138152173006051767715600743270957925233916961929628883910545117949099648320452762390165921931969055746819826938950054889218247971768734645152211720914604364196935741955137306466976801816688515317390030750873745625409172359325623887854149640432944547764964939284408555677695729720335356622691639502848983500607841667511813432762598662016554164122878434534622099638887255226092310278565686192629972384542442449841648713554533921763436691725910303047019018169856843070565830341633286909076184219880490184347021342741301175197157970351765658589852507816822727545295929789215406133118691380337122757096541078769921778688449352905138505177012286298597312312631849995895816524261280170314188286954012606117257182732316223083665592112062260987242593027427687278036023404147822132135181301137391757797150589630387613388151292657050653991710009352681317971598433042108820699391664996905270876596328797686588513194815092256547342275599393641710531424626304213802299151864737053017743291422407844224769041488155415780459164619257994960973146790152456904491659731824266764674438729017792601438281736815569426866393827381553922902705374870313355465819085189385677750310045951922142511342107493027195125200394194467084744105481793971175286602454757078856335159706193142147788052217256535454035040895111303817553243927961935797448413171737924446164262104736934145960831940800450017411217542804017179064629420381400734367129910445892351137247473170604611070558236524467104852989886139670283011432360482174744385973431652302801552554396681330571918300831390725669348540273718086742256878090957751797937814472414646529653588570952807004150510392161873490172988393533225546139137601727720975849680206270699828262030668642605041993331407604095679939636291648201234087578367146048704525423158177421171154344858020190234415296527090473460246228514695385461211929670959162453630471205518352157217258049851253813558240704785111741452704878786623087017049494940623300164736688996258826727333419327325291735165385176079939359765641986945470716686188163421925743578323635680670607003614034987337187224065863614368238004989352816681131305570882847702711335227530042523159923660632372759249447031153258344855924029951369388685987465251653137980951956062987387919995655440331753498273640400316947994943265814102950170369497359404078555993075075192346837768097674083285494196717114024988048199369790370884119983682361716209825416072457778352373128834611887898792511805516664305781935627024484805896657975946950201619731919657930779907369592415890413321569224771202780354481862129177130385329100685812648739526210271905507003840753522518703727300841668251533301)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [308303683483742931675689500,422945295665301740286698263197845112144654424513878641344798536303,137389272077335854617954125024042401495030459150965,4462989228091317018419539421337173796907013980297363599991,1355839157542965338777834591079682522428047,1045471064152048515689720829734577658835729,1263279692931679371526087973231215791354711,20690187310120335588412207662838619,28382569432400834560780818219563237936435723156599232393529522821023413139,4463010185294937658160368070061006637302275901784297780116,28382569432400834438151242665428954335389894215678123194557472320733328294,3464767852448327431445459685091104736222558190919450437258052055085997,19554233678300153738670968645366702,3464767852448278385597821694611803266292160875248699528343090353157040,127827250281060772625381567631150484981695780143154855898773863459895289307085027094574021,126832482754594711569250773492554305124264502432139910349664426821600106982569592443384786,230707383962166117555399021536180766319733676351544747594403155172275420312575]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 533161268404191926506838673825701181819266596818053493743806455747950536229015034719616997773039173398864899664972375799736944010950569459224656153698860640313829954046367352573898754851278960956084834125061965618480165375854557080688809905618106145719505331014754308766132017817400751502628602856807044633353216848482490952856846247657765631421228174963116605180226638043503726701833517189030537541868977397654225003978216694812724319886696825272683957904260232932494479714891804491915006482901549804631500305424081675782150251810974686840585329648152937722944525256459486825913909337581094361525096928328399324469495520477862758290996363596883512138108641398101027975686578681584977006747477988530075679576567157017994617972771376661077746837258603607707197100457758358216710604820299642046948221391247849547311673638032549613964498152963061933357511902348243430766957416065860233371244126325262374196924015728294018799447787812959336233692615904638292568083912523502765766855036018016014939414857079724032494040095975883860290630989755963930383373767974077394204384583975712528460847953048545575531388418632136811747068912190673336091117175631763415646116479123337947509465623042336361763223870078176068346728086398673214227882786662392783523931805547644658952635862256990001999419289137595107310215461956737821674670448018731066010949603960437150030004256707526441086547274732292540977813758103880292887493832671380463392831620188459380489698689140715265526253603106549458792300741538696546684202011164885540266213935313757860969041053780128794512968645417218163531911314776816353426341853303619216424241979072965839229400578446435806202261030026421688785773460272263484456613210522029266481352267242734533543209300461940019882031281688748087268671108284290973934819489409252255163300818455780648228888997991811686803878566019533015982885354206399205706611713880218804882691535876865465868825982428282801807894576516729956492096755049179878804361860384043013654961396663880728661269212488886995567777874141645557642446043664954057599703241710853619930895599927893771074686924438830671044607203407983958042273094688663062265128955886377022005937410559420325863921535654305960323141137480318857364318149587683282662049477076876716364696643189008234976196344129055768176111276844617277505866796626236318254690763872624523265450724679252825454853799633970043086007600611162312482017225338266185833059163496224061868665995625907166605317705758280622428675089931852427169133673856215793574421703839615659553201188954083795087291576035969476157021426107197252181269613028472742782260339170047128582765260193717672134498515643845322699099812180226117643994731608565239464150761094443581214118056217562353590282891934308459634585542983617352952846923331418870698464960471512364533460120108671206595374934261448390758935234344981831289691932587878714115489661438398740614394361511840439987294525229318)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [85080896392756504340539626596307743943,213358294609418352370946936880645223627,15603482558542190934396175609179163418945107254169487587866261582769264385800726131917,6302196416374713380948167677126995955596041499723833816549,4558181610442864103,301058836564314606005335528,168167139416265651387400216849474598381,308313423580819617781560814,18422615200298553850285640030299149463545001455,166173297392874088971662289904080106993,696982703573979861395529346022009296401907,16876995224698504949186386939393524,10385851610439186746674817352381941,276877220794718876200482294,696981373615817341632513648589788972856823,379619974628471217819825656,85080734143383199721626390246577944058,2047347418577496177410013833326671870899708,29856974723799454148540266781783550,7552682823876366831318956255192176631973796765897414882815]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 728163833383157804416411935471547837299430988727310201175483465256849228526790380422595572844087669600809004069785465078196070816005497525775804614013376688636706713641726968072144227043417661174210393974760409724996883553766142721248610392920569412776152230584385633729845036796001574138532296704089557043763212413375528984636165267027623174398407614910381346796558955351944367315681512990706733821631168854939958826582038953737579153106325903141596102752487806586251738579235026389467121124619916783288257135153479640884291093544459239657536482006985587617174711786204552763418284810456820835508988638652557322346410702061874059069105899650237578000957390258066181133940154123271367184771949260582375868007666808256398858526825607933553765546746391339321961311338540046998531262602651172802383205623220443995780240327986448032622428408079497541447837256300443049481316853182724117225912887344417555201110353108613132469045652797541740435743320841372618172377231045471271368097271950085492899243547083312267301531664312505562345199592778144055440580563945311541295780973625361801797033351674826230608628545882268467333475963407794924276603919201037703947579429384110068871154865602342140101289422360881194689175286718975538468543183687015274565516649691913480050438360290515967183815217530271931025815904319001312572943800505849835349235206547414522726204890805338729091863850534017214847716323156475830169596490456316770603734511502092171719610636721588085698812787110689267226949936361460326878023079498954007038731319586419260627407555237756189525696910483914407907636876196256449894893789051912232476009590044942797160952742994441775508540036814650913025759677093954656181360625094715067664764978119379725463777104570518852470595646846488980632453545160159030415262424360874281602643133632434072905524892754774883601593032597362632108906644778769150458842384447662642395282417631690869089815594040104842996700533489517929847641563667541638082608510593593348674461970473168836143099773957179965279066929655574960513903353500848669200626232356213385915198619452009719997120440794377763912359697219664819562282229204504644540641656162320696462566777151612428968619044991715625932490088102749283182119382925197943183975085218865507536697482439540755286265488893083170015518957428621125684404248532917744949329148389050832451235960436692536561738209763587270634648333383997857859362655190614222913225405663220835359141322077361286644349685445256248047644925590050543104538676275448588584248515043918674661021880770711055580524719521714015308986139169333349669456326501824299283119279286355426579223962095361912679903327717532151047521569272698828879020999627905176856953420944894096876208800951971680015723111510004765216881822329541230378170744645648232089250287637336437902436240582540638934002639527476889435423795512871718536605001906398581366628)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [2387034944959824519299019257349,33832327020621847998572786104055303,1355805923273099195525817889362689511863830,19797890041791246993900453969016343,2466271569954772120498770589208,295009337021345648611604020,211586961295182409473635893,3723878399419406447471489758774,143573987109859426045422723119135864378,85080896392741997230722272036958025276,250569863057067081229168362076307961428,137757279540889691803220888449577798779914090853997,1312278360413147995274842091842691581818502,25962752096817538851017276697523847,162184315222357522151095008639450756764,33751197348352005741411744967603869,36560979431948356686118847618582353586789826154542889282254511,1904721992009544791796408155417378347039197676156307698792323278504706923008636601,85080896432399604539817131149016151738,33832327020622881016240913838126779,2416735833167969238120587769533,14318407026049481629844376046253218470037206719,379621450331966111025313475,30830530401702795198710924717504197,1361286998889377628683769286687766368433863,212686865177167964631703080961911338696,212686865038518680231740483573186868937,3109852876785516261938224772811,37192960029470448072397,30107680711777067644623,475134706540772877901379284,470299003262314361202554581,484806113097689911299028694,489641816376148427997853399,494477519654606944696678104,479970409819231394600203993,66503989443240477922567903489661761440692805646042,2227012525008715254307437809966329442907867,4050759847946876227614725977821,3931917597239485893327519921887,120967050125749175565948883182931326688,1263279692931679371525645197321452721190626,120966563040885375977163129169792612068,1125538956567629840861919589501645916984472931685676781,696969406425897053925368457537443566368495,3109777922941762106782305302256,120968835175922738574861149528799852275,14766604454508719723234773482747636,470299004127119853364131573,484806113962495403460605687,493268594771864198888240888,478761484936488648791766777,484806114034561794665297658,470299004199186244568823547,475134707477644761267648252,14766644073426270429672445659199229,120969565312942190842306503468735182591,66503900262036425000156027154821863837675588564737,14766644087935446876937377002764036,478761485242702632563980037,1682476992190567994108867875155371791005447,138850773714670745950153402026555875106371064182539,137389272077335854617864993341213854115237722208013,120970052179905570384733983768374130447,66503900294714168401767349681374536341367351949073,16771837421769348395795847921613321658751039251,120968835235348696458985766420009662228,1904721992009544791796408155417378347039197662861431562803336192803246673484855061,120968916315464673053176118135580473110,1125492916857567991460818139134187438485573731965777688,66504034180863762768205457563753539656785763219228,117293624564035938356561177470644715352647137376030,8118168234968396324455326920794744796356785952,544801048009614160544130187272112985541230223581558592,1904721992009544791796408155417378347039197662861431542989041861655447718803552065,30830530399284500837718460707813186,990985338067531358754149218295869836769091,120968348308949686298071517441769224004,696970071039894946382862043457019874260807,3922014085633074983387780265802,3109834742898240070094595471180,30586943388243852857990029369292621,10385792149422749001145461331375954,4314014399986310145160043444698817803833040166545348711741678444099413,10385851600772502664342442651662167,380875801076542699844777094122802287248686339568640179062016220011815211153240,24340129586531653062113214096357209,3050356800613450082207563691867,212686865038518680231668419382079174492,14318069404789543365324659080500817084430464861,2179012655275465051884344227679,8118168230980062943416963552396439263241877345,305894244658825940918253410,25962752021863400093065534578931555,120968348110838171220980663948849330021,4540037476810340199,127827371697859298954700299486584904276719872880022572575231035915132883263975224480085898,409777240439396729379295034109699450949870314397051387299619059600,310730685897024816115562387,1014536429386728165091283493479832616724723793529219718167899453842646615629217114193025546150,4716002117726323217511970223934161777364851911027924375539004020821884358113997200898976664309997881646888959]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 26181409995994432083025184192839619188975142500034879226821818000702575623101866526213412308557847784890978431713958162273306269005852483140656442761643679093202928386224091015137641771928658673486629242612533377756327993105095162126255037405093173663644592225780321491847179707255509625602786814076328614448774357422471317953903231719975863866101645900684499499589215755516914511624142030798091252570983722592435391913118823024024017499438563036065538690390299802343036869389808520406238408707064669483482206605409000371607225100990781805158216396041450939563674359969543624352624515803171657832728256164912164312662252953310356929092814225061506023232545323685659007900162360539202672976935215578657165087852504079115340766833007292051227330558283216333194593597827710570458421260952075290746409596132350720149301156208206288701949219086279663190977010501596008016342147611889006428694834479237580491448718717577324093452395659204435891263313632721872894749049126664464705655504669403071684796379935338730800372384534907365903232271984182885157377954489305677029885118654260339174459690624861112124170214145827030608314375624248396099799968704555793731270053404228510615569988497483455969809387663323527878822559657026466571161704435439010763924403705065041117005514661872367063401293821341890869173384180291509952797916456620266018541019644041361899868052019679332489812668872767696000130362878229517912192224669082585648781904266888006712002709290006603590749931385887773404403028909192923261341289519457537054198206777644367047216613820086411073158363415586026675024507656394203146590325807911209399572503566968822410968877881753473131566375770320746387832936208850535517339879298078325255628314359335879147002145934190578925058596089258258593337415276257508761799405435210343705397752969091937876748776344983483653512290961611494142079598863252361939623057884205745639174716913982207979495926417769342075969694545717225150938361980086129508907441498769868919678169811012077592445051299340119511290619254455002372668257377682360760978809005615631016157229426240055012485575098272096159740988791683952763395151940554621413652497791417214842349368090456175678619501322443657813822358562277916192409974588521681135069141840147541732690255948519778700616916551044890234888583365455320581291286664118122958597122999624764806882117549634255590460015079434582237528204086701759370700565603717881654734060376588211226824447575784063467362878400572235336432465936164012417146355740121502675579712772020626940878038982018611565026184739646849591482884506540530876287228862115155873075223053681139695979210272415915184816322065303720684265664365714847677054616242861506608869014264176958441551927125651738087716587317281962907959672537785043509330566392400078165523142767999960664749949553140056910570197410670579330293286206378095840356442720653615529255797345850556638881019232969342715534445791716534012428779816863180257879335855931663826446854912162222483981487739953446432521650714757224710283342466174986715698974411523293339898970254143232442461314002699639644467337156226560425691900387883976574567021102553938061502006912253476935502406485693947579555956462409002358530598181228640975485747703043362688858084556234977166423408321855273120414852900)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [270826244899466171747710999,422944693088055071819199189369547401032100497474137147503572957352,270826244899602522196097193,3783299521305050683868794796202,24339961177118580614623372737951915,278084522940498864525490348,2466261898843615305816145082544,276876482906941517497284787,10385851610442138333828395637192884,2971207224918288568648252930229,20528116219524925203885825057306806,20284826341901213554203838450350263,66504034169972067840933682631879420424549928057018,232510008790227635717334979909347942753808308535894231064636205821451715229883,85080734054259980406329507454762236092,85079273245348761317871070309357369533,4463010185294937663621502751076824964047837733148186065087,301057655846588686485731542,46051916294906807707249816997226658951205360041728815620073533801585490141,26043228021892487421968038851885279,3763492480381246538725423757536,85080896313489655462177864517324028133,66504034180845150898986403477806751483931510421757,301058541290275639657806079,165506330457177641579229992759609932036,120968835235347487238018246611481934085,1140458693623836440002085006492689857087433786767948073,1125492916857535322359751735388499218801953505119222059,14318069391495640289815795562383205054618057017,742372687982375016244977230859167319673621260161956159,3783299521305122719464814524737,305895129976396709213681986,212686865157380271538707378892490717507,232510008790227635717334979909347942753808309833968438444640477183125538781527,33945864616760112265562,2047303561842684755108614097099279654631775,1388516235681353426935515057734204079683950,36750364191114777016773,1377627199209766174021050725763718858881484,28383310901693287771445777454118137419927989287894876695024233450992581070,232516082461822420388354325055877102993130838028392050499410734760671539640824,189999819283465560394285930958820195081462442252994973287413981610318756078316146426788351]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 3586006978824655117335030033762518162691145819337696268440277239732639873544455798548407429416069723222461957801997222453691247687352203893754141561836476377698709318718005804062910539115171258414720377693387902014194824657761482881021310149507574349614593133972167422046363737633707533790895425401850946372091448029340924963547262017620133163988514559674101080339244961909223641670253478943123342020394663924304683587864793166526181805532644635249278838372287102548566642192505239020553782743435939003272230328300704953687710080521865927843966162680444108367782343348600975258590211032157734055072088868357369099525966894626831712449368830672843523042699184050223894691518660804618139128631868333353359482349199180797680416532982436580101719994562500119737972708180153819457220337405496490659958996814671385479913729155248499635123201133173318693430042225317783585863477316340735042105317163937659117778617752095919714569305448934616161574045740943042724820362178518145705895929337265113083832791949282502331806141561203942904181374643667202890112077253103020460355297715236266966204773146946524785903275199689540888432183870667255392972191553884665980508541886674814445174333195582661704498501410222474647569554485493096986719835633598411868911352409855369133919780555726241167751254606333088234845015584540007069174671385747651814841541771735119272624138370411440953917029797459304697457559061937241765569655250629481716384945221717566484389466809843410408720408805235380784485369368662530751895281646256991507360968705522105041591754976098808088000744330135261707225352688122542307218641942081368506569441295390397170723239262532112139410164237311764492570230544301575648722096836953804797335893520919353309137399484376946124543643677336937557111892275353825686874284018419092845754865809093199219678220932628979930610890754111130885706533746905069909594300912719079652661034932081867638387954305211750532465500758201287621175799598670881150671634072221784470406341044205161441990455418731873781122778109864361862674228380046925146162705558087362208328284637066882488346722303527283818607387627550774370287808030193656575480697345747868741202263068963245128269611253737236135914108642690202359590131260476187727391915423200023014263125190337701495181010918949724072601505149492160487816903863149286891128716768746230830557610003681307364786190103524600549146341273446453721487195785208089355804614286099761511367560500871492930906464456559423906566359778859787540142870726101565786767296100005208809495296092144651312270863394250065660209208882242500974476249694181267286028102384329686565088752536931866710228317020217519867114927309473727913379922075285860930198622378892644668773602640732808130536173991050037807857266312262705332852974439498562515735906725361799468554121484894107823784231261386861000067515217481483778561986416044319507983911006911745885396820474730084158118603613413216202342293531744261600176182375967118351346124946206478983563845340)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [6302196416374713380948167676879406728040229259076417894965,10385851610444499517067637342779987,305893801954967175890156121,442483380261466877296327260,232510008790227635717334979909347942753808310239814708177662182272605293951701,51628941668949898772949143048612383963286055737782225354374101,34536232493508948868054,2476164203885642158507863915479,304682366927719370751425497,2466254643222392065813353544666,25962752096824622490820177493933020,305892768648989500455467999,305893211515041629108648928,696982703574168056086794538922669722024930,28382569432400834438151242664715325043189490471154330681390182692145085411,748378000485050638811572176085084947727011162485373934,696982703249649478249851455884525466303471,85080896392775852466333774888106900467,8117928630982895777700474756778875099069692916,2317700629729882789380584324085,2971186667128732985179490139126,12283359686043118562654629028111823913401061745997463621655610211687553473517837028434357127101439]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 2618483756978327432816963678746415108565377559397041571169065366701975448334379099513985752331137125664503281591882204912786856794539400428516202095018063757077501523769321491826250698605192817740935587141134267708539088256348771084269061931272744540560829197315031450559833100190672749539466197677445962470147626779017295916869076388429395253306315516040411013964594568990809398601362672053742028408367053462509215017821907991190436835499587417893921842948190189335120841833748632143454521550193910088796360016149602070162210950406050420919645349353751707522357704358588112592982482662584518780492699188385914623460215654081671248947724546390742297293788956000735479835507028219490840538172836103783364425373436357828728718644376543343483489331146247344947397050272795200424981459282246485978100814684411973394859973241501477643278925917279374087964560809086368961427304221865874571227585534616300550964650824731684630946057726938404203278039283708017725404150167871474427609085097142844791819941848394986588238742652871262051239111334516382659181844070741002485118167615579811247498438315683045167508565150842610489312319153585663685670365869551159454822356342554596742089640577534934167066161796925927777035848858863832883821849960346541901603252024053018708446451172654542676428220728289898014412514637800806019798738051859435530542522906339332036957889013594994161012116468910801475294387192737751211849042446997813350481783899057790121508064819681043582863413118317264988543741125885073297785510968651990054551903329221579850816048012133945458752837598332836652302405639811963324212032662799982339711286299491966072255307179061437873120304932902358789706319787332943813471072780986112748002048644298616577013649785053559134048559027351294021090925020779809322121061362814493783041575682628205297883647940141052357380378104552113182960459254035215673624434659586986333430466646577366903983287569493180699097633507587737642131885216998409084775173943289009409569564302916297556351426195774144140868935013370320660339785589507096975682841242676139333806272820420053563602568940605474427275674604870127796003257113487269219226108676873152836938250751045521494784369761345138766302277620945823440883797177986758151016712634080350954362238447924408158080447294985607195627290828637318036060084101763418286902475133933496502981801021174706562851502454937941631346286451707652257690168912007801892390038226693304880908796270666322203967793431040499595310412657019232999522024174680668297740025164795711153723589135964620496158440895495500995996591152229740306332516634211233929763384366611838054528172679774963559490032535504115759120942538229551287929914636711792747572270737391817406043054717948392327484062233866230645672358502600456611607296885809724517195598526626925584564099897009469378884493946344160010977598309242936943480999604116673611525995430796991761787591464929934390202404833001707081244164971863841776268582547733473613916320587317801)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [27499873920593741682237227755210331603747047667208435778487898023750679572,3109815400085126236027799714837,7356523389895652719781458297033915749492965641305297861660,64482852036077279743779399959598304445371017484675544068897836,46493628061101403789645641372412388580162231253696281856298271008896597039,301056475002663029939321904,1361274370087602734178483156825830611172401,120968348348560138711439241727313067063,19148892559436278196878197231664195,3050424504739119251528302050387,299507543555572766805680655682216793898405516755926194031835233396,220048408978779093920857210,64482852036077279743779399959598195503019897432603339135106171,301058541308287835116977277,165507141753537608834506761684247067775,118395950399195983826317429840086650120174567570565,81853548197482073773823499281535049137807171271815,310731275904604802964470922,422944691886548635495835928732318837796681429355318231348525939876,281713513684343827327564965,696981374021653712682104292167166415256743,162184396351992309980209719174290422966,120968267209013367496629974908019031233,3763492480381408793662777605316,10385851615280202795499763614629062,628656664509746806950677006249115474190058712094613212912853728457,990982679043622427382831225576890380205259,990987333207906310672638521394416021454028,310731423892980938812472525,37192905966452840250574,19311191453972049853297000881798352,301056917940693570076490961,310731571052509982317296851,305893211514962445480967380,310731276336950367192038613,220050622912362286677703894,310730685608794444258819287,272039155648322223843523800,2327604145468814806548712471769,9342799277788029921977576067271644340941733289834604870875,9244707590551200020285935932977581875565027247326590876892,1225142812748023071290208958819207831305437,310731276336950367192038622,305893211316804061876665567,1399409924938080157815483147394946203958496,286549217611349277670063329,18824344281917986176958624157088994,66504034169956113291504976131787874840337967791332,305894244352561382026788133,1101574351387680699420209963017610974067464682165681518,6302384988815811719570680287723615625349113233017503235443,14318407021396939443589633826994409810714869112,5149975180688105349435256658040513254999726233039661963765793487306115,112546911607387144897945173327536485562584466636169,117293624564035939248987200031318214006326193962379,2466248593722326672720104013196,10385851542738455350479259406712207,696982703574168056086794466847483229552016,3486193909219849949115162049938,1219692973178111481164949047252329100721555,406215605348722648052940180,696965421338087839006106409514704732929429,66504034169934845237864797028904559545702220217750,5709682305021128614978644914303600364648152471,3723878399419406489255348452760,340930806049409802357521817,18662085013552287127023523980852634,301056327464807408079781276,20852822964248872736445878167616926,117293624395216668730197732378910455716580690935213,7871441898935214747130215635957517421199038174272353713607,14052488814085484980579783488357377114493146832476325812519022181569750951206156988425235405225471]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 22136073552937709345135450567614337473211759041494041960508504808750188018847620156116741639460386119626300558471701762495415737017943426756096124663472713670628703075669782099450631866381829515581883039576596830153570946888323659003295425614288650724858297178889700963654855709083627010191145987726000054712541587540051176159777930948757078847920548475877650031352466697409195017153639883936228499242197595151482064181669005645589250510858305486477788857864323945639314545640683576797002183541396444880777727201528609892244739511355733871729887289651496562625986334740209931912422281921902630851014092572878157305349345928471635752778620946739184239846416581508103736602506389571742043353638320681220907298072022657511785715920138193878096030197702148752146641338601177885267105680850322111065207274274933641081822648436046736725369323782064395539309906265288149777564768132053854363701089903036555729640696285391509258719797600136158189347758066701502941939243832087676942225569650272969932765087430172836580147231717438782570715676601936520745247867858533677979054426181144884605577215974461467593150891197594097054261291664392439773467614744688536544795683186932010687938185765295376948284674454846216401615059420923458515636606368904111082669904385400112527885124429207289835434390818609061031212727084665542060310404360942681803295548678778550788265811858444724537001328799167913315627848406728802661611637322483351781312151139490089395676544074968850916637271323106505715077622593366715117480869047703472945970086096108850920030748721496900295575087935842710765193997337382451727625933571613913141347461738576739596650416943282018442651441013296366753189166829603218493850264561920483008376743755574107832556859493288863644069285592203919401078088353926105191479386049229832026075628470382508035288212840296352195038067030589702677707580657590686859656700037402823692627540605212971473131157664209895993033000565076135424809433640100226822960490987300290309659287052076869373599447866529072571286557306577086439420491943075646699649655575692317431378999071099938879807389205309423538057933622085012360983940159080839426162691952065981737500176781723385098484318968509661614915149483590438879905332233459144135626149579926127175533032743552279570571046721934385401945958392256243536891595226448411363170728280365796101852544180012914927155418580215375172102652969156812552433908441242072681567570887589441759643498410611750973274783381151379940354815515446699523988957278119561941168603161614432805834417552205518168670137255218016428953280185788999076806912314082905890742094630461640826947642595331480346410395898264279149335989455468811044219281071119460938013940028176505845415105044631533343708918041992380692996240205030724019783518879706462038511507164066197381888703862401746416502749542967879450316048958401113377171389326410905278519372028150223440812780670256301308945254475031250263048432225845198627432584250888411448082883975568613867789506307319831474314293368953980627133594793069108170550217577832929309974945165457166668482403414061727517977841153695457686760233959895199612652770453608179345870233943241399949)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [51628966188878552627170875450584053129505438093142164428308136,5709682301696273456530777796160423772669623981,85080896313533177529499704323397304007,3931917597239485917518923120329,302266286590360128391855818,51629137995999483232285811194112131169800208142775334806503243,51628966188878552627170875450584053163355361042351781320081352,3464761270430049100773652985374183939440556885384111615807656215494644,6302382017951302373118054057607658125684158492462833942525,51628966284663177774645134823697573437500899861865253890703358,10170130797863334318121739294914150875048361983]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 752324536868146367488610470186544603848866691632926109824791414443524302602800757219516040995690525950247849420931901731631876486629287811453776351097777903908499972122322783779701402012171519863532244230473342249985784887253967189991448696674338589450577553704924035004323900612044773674148831176642246480770740034343519087037928939138127859170555936475253332323702634634913404223167660985783073119423951119996712575606091464459646083173283204670845731654647266186791390928040400219657863346491226326329976131790943327849576897261277545562404778597921446080202883606605794339694595195909909065608193807833845124382938412293651577561581683156235565622265006605310145672145768097468977862024865109600994505158908635304742425062205807632568024098153529277529216634732325236838699792098577498052083246087445597896554349882196664984523794878847287640972810174628393542965590070277595434024274514730800578884385632287413045791860943694333022722146297257933524605507395038798547938823531133052636038731602964326936213660365757578776591630683375778112955368294205082177461216392097600568371657850526937843500527774016012696129842139419286946620107725296314321287383416701455687728465114229929307727785998188664512934696174268865898526583061302784385697005146208163675228475652947645733719934695261833715348348930601251397102447902588615433223126026339610909621280487043622840207920561872001831230353403157333283739422635744688001668547221038330048588468839032343408961958682800099628100796305599944067025479132166823304068592878379741462664533891144556933950476620942249774370567676301532553746911432549355452165276352502090741107605880092370415946758345741973948827859926717195696189466907108794341756617227044723738935368441013408028999909312072058713661306635104922414966444891499612983598327441422001743514863448612821130447483434392876996875784284877229164582302273634344261849809150123158889726976806522753362700193489394313878293224410855709903045785350051976467566257370500100952039477920248741188694658879569909999647971633779031271914919333796145647060113278415541885374530867130938357378511485229445426162049099063760399769550548684246495908015377905052995322792915465214396638341335287665795409934251724110808440098587966593761754328407977932342053410770826857728644292369986312302915655649257908691665229674023867402376747916268455192257768099222090401739085872732030571312785940643447368587012594081561432848701449379252271104573835829089228385525878542274236007574587602523165854384498594210079086159982565958696148937708402542347579979064594778539107744962425242081449975977312650445096891016139601194817179029976399610738582419699245478154906524353197344489906040260974923951312256205621981201315976244668526700041908349010330541109535611869815696829838639754844439917)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [6302364036728338943746444757151373668312767155024847716547,1742366690066757079198713670484341386363077,6302379002505105212192327162884060683050888431774087791096,51627593042941652016716481299367412863551907543788728706417146,35340405964687852709151075168043490821960480144652328324374627375041724927]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 22955797475319805168859972647289343202705082755156977821929044513949111724195448119809638878689394251548114791354536078642628740158764042107267500711907983482115359036455270275368415183249746917023699643514724197531003678361126533661905146168467936088626516451319358149101120230255061960169461119210812408872888874871934780013787763399443935768903626345027637451389864677078775919756405932092679539254699388969339219956354022335411463347604306875209346241673180340950108026468892804790257267975259095372374506870092281038619913961740370698855079147331185863554882567149081173672798212779429102788827332378633934321669311506818581969935869940482230816115832452764899259355336046661600871978154251304194759037837304329983960369388507997032684029411625944157431031913068523916673976081716516086414097899094739340537624664937020860021718501360613284504836918994591494731431661841078319092871257548778563748973353192053075319037170636674513806635624659436856008959949902503604073826463163671074908326786788802460839028017755751745347679573358303254654888517764929052937600310166503049453443664193645159574476843213787218757685410782768234210816688526333568912089963043184017539890094652068572604224230636333385429929673481399009304739813103157661310061591814646794686214724585566979601253994885266667829590737805907543038977931979747716725901291171419158392795641208091361770103808820723361762968572098259294041096838575908518860299888337782716975795305137989871363366288630027626038339438932811475417423959706030580152789849813469519176210484243093143530730049377054827967990835848423086244425546657843245397846613862173853962022717496634363103396670270088840467613792366208869659268557300379893718390947024643154151785090112277031040851598029705696168104359793386886508803317697002676344151260078905351572909276657861621068057371607445942282457104934450705656786815409131301234255067854324579499176928079769947869072422678764178493071832823027322597854527577330900484384502059246366973675582970457618078573253430289772165065480973769760411244922094015797759630093250409531834714137148251127256955883664865585420744583720315477609078625198330884664904173624961986325910580975819423417107915807695960107863608432409077693553493867945048376532144044909872288779958259124068203252433980653261592538753867145405664214192344689217075334060119935973431550529802814236585154386191348297572323235861521025523952465694799201927841136355309272685539971642915815710477815263391405248903321563599940931398599301081201166320479798971884231009773947853004850207666405772053255483038037783231314534826011836612250630106949562662559198630137564839040483259480703496732387861136219401988899753203216798412927609857812053283715696469742808091076955836335318612999111807469373638641528941862994232592557076352)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [93910044675688644959730447770865500219564486836876]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 141 s25 16896 (Replay.Compact.unpack 141 16896 36673489660545849715768999390043174637586450196297999835192474345409629904162492531365884358495095844362251086296550465323405116170646690413103978430308232871321052413531260341664988652981510000403940898610210926332984095203351123581925627518785259566895906137512239874158503641516357983501610701623363868395325777804949575810236113382589340282754814927570754829267246503384635256861985871471141757268974703110005814531987962834062020630980392437459591993970246669039839033804515050052749421556354304916896710541769650495533342896626737431377867403269143216295581265355059822728309960041655391738170153078851704490063036380829584336506619696829798225522403461465270255152538048093718956692158533954191743932668479029287243246578304891443255434678372797)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178474632390853426734978938351933266631025068048690957147566224965632000 := by
  have h := step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))) 17036
  rw [show get s26 17036 = 231584178474632390853426734978938351933266631025068048690957147566224965632000 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have bit10 : assign z 63 = true := by
    have eq : assign z 63 = true ↔ Seen z 62 0 := cell (x:=62) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 27 = false := by
    have eq : assign z 27 = true ↔ Seen z 26 0 := cell (x:=26) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178474632390853426734978938351933266631025068048690957147566224965632000 : Nat).testBit i → i=40 ∨ i=45 ∨ i=53 ∨ i=54 ∨ i=127 ∨ i=128 ∨ i=157 ∨ i=169 ∨ i=180 ∨ i=182 ∨ i=192 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178474632390853426734978938351933266631025068048690957147566224965632000 : Nat) < 2^k := lt_of_lt_of_le (show (231584178474632390853426734978938351933266631025068048690957147566224965632000 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178474632390853426734978938351933266631025068048690957147566224965632000 : Nat).testBit i.val → i.val=40 ∨ i.val=45 ∨ i.val=53 ∨ i.val=54 ∨ i.val=127 ∨ i.val=128 ∨ i.val=157 ∨ i.val=169 ∨ i.val=180 ∨ i.val=182 ∨ i.val=192 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
