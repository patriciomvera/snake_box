import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (leaf 10939883651))) (.fork (.fork (leaf 10939949187) (leaf 58638879653990817760051331)) (.fork (leaf 11545476112387) (leaf 20341569134595))))) (.fork (.fork (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 81922811273347) (leaf 108311090339971))) (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (leaf 90719709601923)))) (.fork (.fork (.fork (leaf 108311895646339) (leaf 7231862348606289805445)) (.fork (leaf 39033266823171) (leaf 39033669476355))) (.fork (.fork (leaf 39034206347267) (leaf 109410601984131)) (.fork (leaf 109411004637315) (leaf 109411541508227))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 109412615250051) (.fork (leaf 1122313) (leaf 40133315338245))) (.fork (.fork (leaf 79791760605869319544422404) (leaf 84122371432581)) (.fork (leaf 92919001325701) (leaf 92919001391241)))) (.fork (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (leaf 41232558546947))) (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 41234571812867) (leaf 111609893707907))))) (.fork (.fork (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (leaf 1155085))) (.fork (.fork (leaf 24740957921293) (leaf 42334217707533)) (.fork (leaf 24740957888517) (leaf 42334217805837)))) (.fork (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 112711552868493) (leaf 6346382602072256233604))) (.fork (.fork (leaf 7526974222789667537028) (leaf 7527046286980976582794)) (.fork (leaf 7527046286980775231620) (leaf 1171471))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 25840603766799) (.fork (leaf 81605370723245044522893318) (leaf 96217938927759))) (.fork (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)) (.fork (leaf 7600842271574514024582) (leaf 82208726765350394861289480)))) (.fork (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849055752)) (.fork (leaf 114908697043081) (leaf 6493974569610265067656))) (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))))) (.fork (.fork (.fork (.fork (leaf 7674638256168252833928) (leaf 1204243)) (.fork (leaf 14844950634499) (leaf 82814444134824463330082835))) (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 98416291111043) (leaf 116008477155459)))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 7748434236364146507923) (leaf 1220629))) (.fork (.fork (leaf 46731190509587) (leaf 46731190509573)) (.fork (leaf 99516071190675) (leaf 117108257235091))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 117110136283283) (leaf 99516071190661)) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (.fork (leaf 117110136283269) (leaf 1237015)) (.fork (leaf 84023517438318590189256710) (leaf 87421443301523)))) (.fork (.fork (.fork (leaf 118207768879251) (leaf 118208171548823)) (.fork (leaf 7896026205551422750854) (leaf 1253401))) (.fork (.fork (leaf 84122774184073) (leaf 119307817394327)) (.fork (leaf 101715094462601) (leaf 88520954912905))))) (.fork (.fork (.fork (.fork (leaf 119307817394325) (leaf 119307280490633)) (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488))) (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)))) (.fork (.fork (.fork (leaf 1269787) (leaf 32437673631771)) (.fork (leaf 32437539397651) (leaf 50029725442067))) (.fork (.fork (leaf 50031738724379) (leaf 32437673615379)) (.fork (leaf 50031738740763) (leaf 102815008776339))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 120407194820755) (.fork (leaf 120409073901723) (leaf 120409073868947))) (.fork (.fork (leaf 8043492070650799079562) (leaf 8043618172539944263818)) (.fork (leaf 8043618171440365453450) (leaf 18143888236557)))) (.fork (.fork (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084)) (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668))) (.fork (.fork (leaf 85837127663781805736230924) (leaf 1302559)) (.fork (leaf 52229017165851) (leaf 52231030431771))))) (.fork (.fork (.fork (.fork (leaf 86441664369572614550798358) (leaf 87421577519247)) (.fork (leaf 122606218076303) (leaf 7010483411371519295630))) (.fork (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)))) (.fork (.fork (.fork (leaf 8191210140077751713934) (leaf 1318945)) (.fork (leaf 18144022470673) (leaf 35736342749213))) (.fork (.fork (leaf 35736342749201) (leaf 53330676293663)) (.fork (leaf 35736342732817) (leaf 53328528777233))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53330676293661) (.fork (leaf 53330676293649) (leaf 88521357598865))) (.fork (.fork (leaf 123705863954585) (leaf 123705863954577)) (.fork (leaf 123705863905425) (leaf 8265006124671624773776)))) (.fork (.fork (.fork (leaf 1335331) (leaf 23641983311875)) (.fork (leaf 91820295217283) (leaf 94019318472835))) (.fork (.fork (leaf 94019452690563) (leaf 98417499201667)) (.fork (leaf 124805778268291) (leaf 98417767637123))))) (.fork (.fork (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 55528357404707) (leaf 55528357404677))) (.fork (.fork (leaf 88253503491431971867082756) (leaf 95119098552483)) (.fork (leaf 99517145063587) (leaf 125905424130211)))) (.fork (.fork (.fork (leaf 99517413499043) (leaf 125906229436579)) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (leaf 125905424130181))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125906229436549))) (.fork (.fork (leaf 8412490009117514285188) (leaf 1368103)) (.fork (leaf 96218610196643) (leaf 127004935774371)))) (.fork (.fork (.fork (leaf 127005338443943) (leaf 8486322021408760414342)) (.fork (leaf 8486322024707295297670) (leaf 101716168319113))) (.fork (.fork (leaf 128105521225897) (leaf 6789194545579406164104)) (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240))))) (.fork (.fork (.fork (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)) (.fork (leaf 8560118009301034107016) (leaf 1400875))) (.fork (.fork (leaf 32438747504683) (leaf 32438613270563)) (.fork (leaf 58826892337187) (leaf 58827831877675)))) (.fork (.fork (.fork (leaf 58827831894059) (leaf 58827831861283)) (.fork (leaf 90068884532267569981440010) (leaf 96218878664867))) (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 102815948431523) (leaf 129205167038635))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102816082649251) (leaf 129204361715875)) (.fork (leaf 129205167055019) (leaf 6862972516324592599178))) (.fork (.fork (leaf 8633859947400709554314) (leaf 8633913990596238000266)) (.fork (leaf 8633913991695749628042) (leaf 1417261)))) (.fork (.fork (.fork (leaf 26941055131685) (leaf 26941055131661)) (.fork (leaf 59926672416811) (leaf 59926403964941))) (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 103915728511147)) (.fork (leaf 103915460059277) (leaf 130304812884139))) (.fork (.fork (leaf 130303739125901) (leaf 130304812916909)) (.fork (leaf 103915460010125) (leaf 130303739076749)))) (.fork (.fork (.fork (leaf 130304812884109) (leaf 6936768500368374268044)) (.fork (leaf 8707709976289488486564) (leaf 8707655931444491223180))) (.fork (.fork (leaf 8707709976289488437388) (leaf 1433647)) (.fork (leaf 61026184060971) (leaf 61026049810471))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957943850287122169870) (leaf 105015240155303))) (.fork (.fork (leaf 105015105904807) (leaf 96218744414351)) (.fork (leaf 131404458746027) (leaf 131403384938639)))) (.fork (.fork (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)) (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726))) (.fork (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)) (.fork (leaf 1450033) (leaf 35737416622125))))) (.fork (.fork (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 35737416622097) (leaf 62126769446959))) (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62125695672337) (leaf 62126769446929)))) (.fork (.fork (.fork (leaf 97318524526761) (leaf 97318524526737)) (.fork (leaf 132503030849709) (leaf 97318524493969))) (.fork (.fork (leaf 132503030849705) (leaf 97318390276241)) (.fork (leaf 132503030833321) (leaf 132503030800529))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8855301943827497320592) (.fork (leaf 8855301943827363070096) (leaf 1466419))) (.fork (.fork (leaf 63225878470707) (leaf 63225878437923)) (.fork (leaf 63225878437907) (leaf 92484965266054652776169490)))) (.fork (.fork (.fork (leaf 133603213615283) (leaf 133602810945699)) (.fork (leaf 133602810945683) (leaf 133603213598883))) (.fork (.fork (leaf 133603213598867) (leaf 1482805)) (.fork (leaf 103916265447603) (leaf 103915996995749))))) (.fork (.fork (.fork (.fork (leaf 103916265447589) (leaf 103916265447573)) (.fork (leaf 103915996881045) (leaf 134702859460773))) (.fork (.fork (leaf 134702322458773) (leaf 6936804533563976614036)) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)))) (.fork (.fork (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)) (.fork (leaf 9002857885867424645268) (leaf 93696104730988573316399126))) (.fork (.fork (leaf 1515577) (leaf 66524816023607)) (.fork (leaf 66524816023605) (leaf 66524816023577))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 101716973658265) (.fork (leaf 1531963) (leaf 34638576050203))) (.fork (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770)) (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)))) (.fork (.fork (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546))) (.fork (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)) (.fork (leaf 1548349) (leaf 35738222026797))))) (.fork (.fork (.fork (.fork (leaf 35738222026781) (leaf 68723839311931)) (.fork (leaf 33539064438813) (leaf 68723570860077))) (.fork (.fork (leaf 68723570860061) (leaf 35738221912093)) (.fork (leaf 68723839311917) (leaf 68723839311901)))) (.fork (.fork (.fork (leaf 68723570745373) (leaf 103916399665325)) (.fork (leaf 139100906021045) (leaf 139100906021037))) (.fork (.fork (leaf 139100905971885) (leaf 9298023808194401632412)) (.fork (leaf 1564735) (leaf 35738356244535))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 35738356244527) (leaf 35738356244511)) (.fork (leaf 69823350956091) (leaf 35738356211759))) (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (.fork (leaf 69823350956063) (leaf 34638576148511)) (.fork (leaf 69823216705591) (leaf 34638576082975))) (.fork (.fork (leaf 69823216705583) (leaf 69823216705567)) (.fork (leaf 105015911243935) (leaf 140200551866543))))) (.fork (.fork (.fork (.fork (leaf 140200551866527) (leaf 140200551768223)) (.fork (leaf 9371810785588751548590) (leaf 9371810785588751548574))) (.fork (.fork (leaf 9371810785588483047582) (leaf 35738356228145)) (.fork (leaf 35738356228129) (leaf 96718788228421268288176160)))) (.fork (.fork (.fork (leaf 1613893) (leaf 55531042054213)) (.fork (leaf 55531042086981) (leaf 55531042021381))) (.fork (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380)) (.fork (leaf 125907840344261) (leaf 125908377215173))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 117111478853765) (.fork (leaf 125908377247941) (leaf 117111747289221))) (.fork (.fork (leaf 125908377182341) (leaf 8412670172896167502018)) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)))) (.fork (.fork (.fork (leaf 8412670170696942895236) (leaf 8412670172895966150788)) (.fork (leaf 70) (leaf 198))) (.fork (.fork (leaf 807167736395659413314345648134) (leaf 14430052551)) (.fork (leaf 15503794375) (leaf 13490512007))))) (.fork (.fork (.fork (.fork (leaf 15503909063) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (leaf 1646665))) (.fork (.fork (leaf 44535120453701) (leaf 57729259987013)) (.fork (leaf 48933703852103) (leaf 57729796874311)))) (.fork (.fork (.fork (leaf 44535120453641) (leaf 57730333745223)) (.fork (leaf 57729259986953) (leaf 114912455614661))) (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 110514274869385) (leaf 119311039013063))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 128107132035271) (.fork (leaf 114912455614601) (leaf 128107668906183))) (.fork (.fork (leaf 128106595147913) (leaf 8560262142083443753096)) (.fork (leaf 74) (leaf 202)))) (.fork (.fork (.fork (leaf 817072465783336024931681452042) (leaf 14698520779)) (.fork (leaf 15772262603) (leaf 13758980235))) (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))))) (.fork (.fork (.fork (.fork (leaf 1679437) (leaf 44535388921925)) (.fork (leaf 44535388921869) (leaf 51132458688581))) (.fork (.fork (leaf 51132458688525) (leaf 114912724082885)) (.fork (leaf 130306155323595) (leaf 114912724082829)))) (.fork (.fork (.fork (leaf 121509793849541) (leaf 130305886871749)) (.fork (leaf 112713566560397) (leaf 130306960629963))) (.fork (.fork (leaf 121509793849485) (leaf 130305886871693)) (.fork (leaf 8707854109071898083468) (leaf 44535523139655))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 43435743043599))) (.fork (.fork (leaf 1712209) (leaf 62127843418129)) (.fork (leaf 53331750363153) (leaf 62128917192721)))) (.fork (.fork (.fork (leaf 101553901350691461298487368) (leaf 101553310987325458780586000)) (.fork (leaf 101553901283135817486237712) (leaf 123709085556937))) (.fork (.fork (leaf 123709085556881) (leaf 132505178579089)) (.fork (leaf 132506252353737) (leaf 123709085524113))))) (.fork (.fork (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360))) (.fork (.fork (leaf 63227757764691) (leaf 63227623530515)) (.fork (leaf 133605092925651) (leaf 133605361361107)))) (.fork (.fork (.fork (leaf 133604958691475) (leaf 133605361377491)) (.fork (leaf 133605092909203) (leaf 48933972369429))) (.fork (.fork (leaf 48933972254741) (leaf 51132995510293)) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974726246480931749908)) (.fork (leaf 102762974726248130400518164) (leaf 8117540287063797563540))) (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)))) (.fork (.fork (.fork (leaf 1761367) (leaf 52232641372183)) (.fork (leaf 119311441748167) (leaf 122610110881991))) (.fork (.fork (leaf 135804250415303) (leaf 119311441649815)) (.fork (leaf 9076798002144061571222) (leaf 1777753))))) (.fork (.fork (.fork (.fork (leaf 66526426882133) (leaf 66526963769429)) (.fork (leaf 66526426865737) (leaf 66526963769417))) (.fork (.fork (leaf 119311441764505) (leaf 123709622509721)) (.fork (leaf 123709622493337) (leaf 119311307448473)))) (.fork (.fork (.fork (leaf 123709622395033) (leaf 52233044189259)) (.fork (leaf 52232909840411) (leaf 122610245001371))) (.fork (.fork (leaf 120410684874907) (leaf 1810525)) (.fork (leaf 68725987057755) (leaf 53332555816989))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 51133398294557) (.fork (leaf 68725718605853) (leaf 68725987057749))) (.fork (.fork (leaf 53332555767837) (leaf 53332555702301)) (.fork (leaf 68725987057693) (leaf 51132995575837)))) (.fork (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 123709890978005) (leaf 139103053766869))) (.fork (.fork (leaf 123709890928845) (leaf 139103322218701)) (.fork (leaf 139103053717709) (leaf 9298167940976811278492))))) (.fork (.fork (.fork (.fork (leaf 9298154428528259072156) (leaf 1826911)) (.fork (leaf 69825498701915) (leaf 53332690034719))) (.fork (.fork (leaf 69825498701911) (leaf 53332690001951)) (.fork (leaf 69825498701855) (leaf 69825364451359)))) (.fork (.fork (.fork (leaf 105784551419033653416149022) (leaf 105785658223678075989245982)) (.fork (leaf 140202833862875) (leaf 123710025195679))) (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862815) (leaf 140202699612375))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 122610245099679) (.fork (leaf 140202699612319) (leaf 140202699579551))) (.fork (.fork (leaf 9371954918371161194702) (leaf 1843297)) (.fork (leaf 53332690051153) (leaf 53332689952801)))) (.fork (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929469984315408416)) (.fork (leaf 141302345490653) (leaf 141302345490649))) (.fork (.fork (leaf 141302345490641) (leaf 141302345490593)) (.fork (leaf 141302345474257) (leaf 141302345441489))))) (.fork (.fork (.fork (.fork (leaf 141302345441441) (leaf 8302034753247350751392)) (.fork (leaf 63228831637603) (leaf 63229100073059))) (.fork (.fork (leaf 63228697403427) (leaf 133606166798563)) (.fork (leaf 133606435234019) (leaf 133606032564387)))) (.fork (.fork (.fork (leaf 133606166782115) (leaf 133606435217571)) (.fork (leaf 8634112179769926238370) (leaf 107598678076773038304280644))) (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)) (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125909316706469) (.fork (leaf 130307766132933) (leaf 130307497435301))) (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)))) (.fork (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 61029942616135) (leaf 61029808365639))) (.fork (.fork (leaf 61029808136231) (leaf 131407277777095)) (.fork (leaf 135805324288199) (leaf 128108608413863))))) (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 135805726941383)) (.fork (leaf 131407143297191) (leaf 9076870068535266394278))) (.fork (.fork (leaf 1908841) (leaf 66527500755045)) (.fork (leaf 66528037642341) (leaf 66527500738633)))) (.fork (.fork (.fork (leaf 66528037642313) (leaf 132506789404901)) (.fork (leaf 128108608659625) (leaf 132506789404841))) (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 128108474212521) (leaf 132506789159081))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9150666052579048063176) (leaf 1925227)) (.fork (leaf 61030076604459) (leaf 109412288176133265261609002))) (.fork (.fork (leaf 131407546245323) (leaf 138004616011979)) (.fork (leaf 130307900137643) (leaf 131407411962059)))) (.fork (.fork (.fork (leaf 131407411765419) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (leaf 62129722712165))) (.fork (.fork (leaf 59930565189677) (leaf 68726792478765)) (.fork (leaf 68727060930661) (leaf 62129722662989))))) (.fork (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930605)) (.fork (leaf 62129722466349) (leaf 68726792429613))) (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 132507057873125) (leaf 132507057873069)))) (.fork (.fork (.fork (leaf 139104127639781) (leaf 130307900350637)) (.fork (leaf 139104127639725) (leaf 139104396091621))) (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091565) (leaf 132507057627309))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104127590605) (.fork (leaf 139104127590573) (leaf 130307497500845))) (.fork (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084)) (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476)))) (.fork (.fork (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292)) (.fork (leaf 1957999) (leaf 69826572574827))) (.fork (.fork (leaf 62129856929839) (leaf 69826572574823)) (.fork (leaf 62129856897071) (leaf 69826572574767))))) (.fork (.fork (.fork (.fork (leaf 69826438291503) (leaf 110620845065368920025317422)) (.fork (leaf 110621361574202983892762670) (leaf 140203907735787))) (.fork (.fork (leaf 132507192090799) (leaf 140203907735783)) (.fork (leaf 132507192058031) (leaf 140203907735727)))) (.fork (.fork (.fork (leaf 131407411994799) (leaf 140203773485231)) (.fork (leaf 140203773452463) (leaf 9372026984762366017742))) (.fork (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102)) (.fork (leaf 9372026984762097385646) (leaf 9372022478413690945710))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1974385) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))) (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 132507192107241) (leaf 141303419363565)))) (.fork (.fork (.fork (leaf 141303419363561) (leaf 141303419363537)) (.fork (leaf 141303419363505) (leaf 141303419347177))) (.fork (.fork (leaf 132507057856721) (leaf 141303419347121)) (.fork (leaf 141303419314385) (leaf 8892402629997261095088))))) (.fork (.fork (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (leaf 8255348851))) (.fork (.fork (leaf 7852679267) (leaf 7852679251)) (.fork (leaf 7852679219) (leaf 8255365235)))) (.fork (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 7986896947) (leaf 8255332451))) (.fork (.fork (leaf 8255332435) (leaf 8255332403)) (.fork (leaf 7718330451) (leaf 7718330419))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 916112505662633731795905560626) (.fork (leaf 16577896691) (leaf 16846332147))) (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (leaf 16846348531)))) (.fork (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (leaf 16846315747))) (.fork (.fork (leaf 16846315731) (leaf 16846315699)) (.fork (leaf 16309313747) (leaf 16309313715))))) (.fork (.fork (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 2007157) (leaf 68727597867123))) (.fork (.fork (leaf 66528306159717) (leaf 66528306159701)) (.fork (leaf 68727329415269) (leaf 68727329415253)))) (.fork (.fork (.fork (leaf 64329148571733) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 139104664576181))) (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 2023543))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69827109511283) (leaf 66528440377447)) (.fork (leaf 66528440377431) (leaf 66528440377399))) (.fork (.fork (leaf 69826975260775) (leaf 69826975260759)) (.fork (leaf 69826975260727) (leaf 140204310421735)))) (.fork (.fork (.fork (leaf 140204310421719) (leaf 66528440164409)) (.fork (leaf 66527500640313) (leaf 113643749955258445950943320))) (.fork (.fork (leaf 2056315) (leaf 69827377979507)) (.fork (leaf 68727732068459) (leaf 68727732068443))))) (.fork (.fork (.fork (.fork (leaf 68727732068411) (leaf 69827243696187)) (.fork (leaf 67627683504187) (leaf 67627683373115))) (.fork (.fork (leaf 139105067229419) (leaf 139105067229403)) (.fork (leaf 139105067229371) (leaf 140204578857195)))) (.fork (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 138005018665147) (leaf 138005018534075))) (.fork (.fork (leaf 2072701) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114852565098911132447113276) (.fork (leaf 114852675792886373586534460) (leaf 141304224768189))) (.fork (.fork (leaf 141304224653501) (leaf 141304224522429)) (.fork (leaf 139104127525053) (leaf 9335178535360133824700)))) (.fork (.fork (.fork (leaf 2089087) (leaf 115457138711704186634747998)) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894))) (.fork (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)) (.fork (leaf 141304358985967) (leaf 141304358953199))))) (.fork (.fork (.fork (.fork (leaf 141304358887647) (leaf 141304358887615)) (.fork (leaf 9408965512754617893054) (leaf 2105473))) (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023841377) (leaf 70927023841345)))) (.fork (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023808577) (leaf 70927023743073))) (.fork (.fork (leaf 70927023743041) (leaf 70927023611969)) (.fork (leaf 70926889590897) (leaf 70926889590881))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70926889590849) (.fork (leaf 70926889525313) (leaf 70926889394241))) (.fork (.fork (leaf 70926621089889) (leaf 70926621089857)) (.fork (leaf 70926620958785) (leaf 70926084087873)))) (.fork (.fork (.fork (leaf 141304359002353) (leaf 141304359002337)) (.fork (leaf 141304358904033) (leaf 141304224686305))) (.fork (.fork (leaf 9482770506747171700928) (leaf 9482770506747171569856)) (.fork (leaf 9482770504547611443392) (leaf 9482761497348356702400))))) (.fork (.fork (.fork (.fork (leaf 3162371) (leaf 3187075)) (.fork (leaf 3195139) (leaf 3227907))) (.fork (.fork (leaf 3252619) (leaf 3260675)) (.fork (leaf 3285391) (leaf 3293443)))) (.fork (.fork (.fork (leaf 3326211) (leaf 3350935)) (.fork (leaf 3416479) (leaf 3449251))) (.fork (.fork (leaf 3482023) (leaf 3514795)) (.fork (leaf 3547567) (leaf 3383707))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3178761) (.fork (leaf 3211529) (leaf 3227913))) (.fork (.fork (leaf 3211535) (leaf 3244303)) (.fork (leaf 3326223) (leaf 3457297)))) (.fork (.fork (.fork (leaf 3522833) (leaf 3358995)) (.fork (leaf 3211543) (leaf 3391773))) (.fork (.fork (leaf 3490077) (leaf 3522845)) (.fork (leaf 3522847) (leaf 3309861))))) (.fork (.fork (.fork (.fork (leaf 3195179) (leaf 3326251)) (.fork (leaf 3375405) (leaf 3391789))) (.fork (.fork (leaf 3440941) (leaf 3457325)) (.fork (leaf 3359023) (leaf 3408175)))) (.fork (.fork (.fork (leaf 3522863) (leaf 3277107)) (.fork (leaf 3359031) (leaf 3424567))) (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3440955) (leaf 3473723))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3506491) (leaf 3522875)) (.fork (leaf 3350935) (leaf 3375425))) (.fork (.fork (leaf 3408193) (leaf 3440961)) (.fork (leaf 3473729) (leaf 3506497)))) (.fork (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3227973) (leaf 3342661))) (.fork (.fork (leaf 3162439) (leaf 3211591)) (.fork (leaf 3227975) (leaf 3342663))))) (.fork (.fork (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (leaf 3342667))) (.fork (.fork (leaf 3178833) (leaf 3211601)) (.fork (leaf 3244369) (leaf 3342673)))) (.fork (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3539285) (leaf 3244383))) (.fork (.fork (leaf 3318163) (leaf 3408225)) (.fork (leaf 3473761) (leaf 3490145))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3514795) (.fork (leaf 3391845) (leaf 3424613))) (.fork (.fork (leaf 3359083) (leaf 3457387)) (.fork (leaf 3211631) (leaf 3342703)))) (.fork (.fork (.fork (leaf 3375473) (leaf 3408241)) (.fork (leaf 3457393) (leaf 3482023))) (.fork (.fork (leaf 3539313) (leaf 3359091)) (.fork (leaf 3252619) (leaf 3408249))))) (.fork (.fork (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3187075) (leaf 3219847))) (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (leaf 3441021)))) (.fork (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (leaf 3359103))) (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3473791) (leaf 3539327))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 67) (.fork (leaf 195) (leaf 1138695))) (.fork (.fork (leaf 1138823) (leaf 9663807495)) (.fork (leaf 10604306462) (leaf 11275395112)))) (.fork (.fork (.fork (leaf 12214255623) (leaf 12214919222)) (.fork (leaf 12483354682) (leaf 15033491552))) (.fork (.fork (leaf 15301927012) (leaf 16107233392)) (.fork (leaf 16912539772) (leaf 17046757502))))) (.fork (.fork (.fork (.fork (leaf 9664815120) (leaf 10604339230)) (.fork (leaf 11275427880) (leaf 11678081070))) (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 12483387450) (leaf 15033524320)))) (.fork (.fork (.fork (leaf 15301959780) (leaf 16107266160)) (.fork (leaf 16912572540) (leaf 17046790270))) (.fork (.fork (leaf 86871082516496) (leaf 95667175669776)) (.fork (leaf 100065222246416) (leaf 102264245534736))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9664323600) (.fork (leaf 123154966773776) (leaf 125353990062096))) (.fork (.fork (leaf 131951059927056) (leaf 138548129792016)) (.fork (leaf 139647641436176) (leaf 92369580261406)))) (.fork (.fork (.fork (leaf 95668115193886) (leaf 100066161770526)) (.fork (leaf 102265185058846) (leaf 123155906297886))) (.fork (.fork (leaf 125354929586206) (leaf 131951999451166)) (.fork (leaf 138549069316126) (leaf 139648580960286))))) (.fork (.fork (.fork (.fork (leaf 94569274638376) (leaf 95668786282536)) (.fork (leaf 100066832859176) (leaf 102265856147496))) (.fork (.fork (leaf 13892911144) (leaf 116559507521576)) (.fork (leaf 123156577386536) (leaf 125355600674856)))) (.fork (.fork (.fork (leaf 131952670539816) (leaf 138549740404776)) (.fork (leaf 139649252048936) (leaf 95669054717996))) (.fork (.fork (leaf 100067101294636) (leaf 125355869110316)) (.fork (leaf 131952938975276) (leaf 138550008840236))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 100067235512366) (leaf 125356003328046)) (.fork (leaf 131953073193006) (leaf 138550143057966))) (.fork (.fork (leaf 139649654702126) (leaf 102266795671606)) (.fork (leaf 12214460470) (leaf 13893025846)))) (.fork (.fork (.fork (leaf 116560447045686) (leaf 123157516910646)) (.fork (leaf 125356540198966) (leaf 131953610063926))) (.fork (.fork (leaf 138550679928886) (leaf 139650191573046)) (.fork (leaf 123157785346106) (leaf 125356808634426))))) (.fork (.fork (.fork (.fork (leaf 131953878499386) (leaf 138550948364346)) (.fork (leaf 139650460008506) (leaf 16107044943))) (.fork (.fork (leaf 17046683727) (leaf 123159530176596)) (.fork (leaf 125358553464916) (leaf 139652204838996)))) (.fork (.fork (.fork (leaf 131956428636256) (leaf 138553498501216)) (.fork (leaf 139653010145376) (leaf 131956697071716))) (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 139654083887216) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 9] (by decide)),(m.upC 1 0 [0, 3, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 9, 33] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩,⟨⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [7, 21, 37] (by decide))⟩,⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))⟩⟩,⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.upC 7 1 [5, 3, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩,⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 24] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩,⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 9, 3] (by decide)),(m.upC 11 1 [10, 15, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 3, 27] (by decide)),(m.upC 11 1 [9, 15, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 11 1 [9, 15, 43] (by decide)),(m.upC 11 1 [9, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩,⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 8, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)),⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.upC 13 0 [12, 15, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.upC 14 0 [15, 12, 46] (by decide)),(m.upC 14 0 [12, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.upC 14 1 [12, 10, 6] (by decide))⟩,⟨(m.upC 14 1 [12, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩,⟨(m.upC 15 0 [14, 13, 7] (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 7, 31] (by decide)),(m.upC 15 0 [13, 7, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 15 0 [13, 31, 47] (by decide)),⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 24, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 0, 48] (by decide)),(m.upC 16 1 [20, 24, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 21, 49] (by decide)),(m.upC 17 0 [21, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 17 1 [21, 25, 1] (by decide)),⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩,⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)),(m.upC 19 1 [17, 27, 3] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 16, 52] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.upC 20 0 [16, 28, 52] (by decide))⟩,⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩,⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 0 [20, 23, 17] (by decide)),(m.upC 21 0 [20, 23, 5] (by decide))⟩,⟨(m.upC 21 0 [20, 23, 53] (by decide)),(m.upC 21 0 [20, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 23, 29] (by decide))⟩,⟨(m.upC 21 1 [20, 29, 5] (by decide)),(m.upC 21 1 [20, 29, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 5, 53] (by decide)),(m.upC 21 1 [23, 29, 53] (by decide))⟩,⟨(m.upC 21 1 [17, 29, 5] (by decide)),(m.upC 21 1 [17, 5, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [29, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.upC 22 0 [23, 20, 54] (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 18, 30] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 18, 30] (by decide)),(m.upC 22 1 [20, 18, 6] (by decide))⟩,⟨(m.upC 22 1 [20, 30, 54] (by decide)),(m.upC 22 1 [18, 6, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 0 [21, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 21, 19] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [21, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)),⟨(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩,⟨⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩,⟨(m.upC 25 1 [24, 27, 29] (by decide)),(m.upC 25 1 [24, 29, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 25 1 [27, 29, 17] (by decide)),(m.upC 25 1 [27, 29, 9] (by decide))⟩,⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.upC 25 1 [29, 17, 57] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [17, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 31, 59] (by decide))⟩,⟨(m.upC 27 0 [25, 31, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)),⟨(m.sepC 28 (by decide)),(m.upC 28 0 [30, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 31, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [28, 31, 13] (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.upC 29 0 [31, 21, 13] (by decide))⟩,⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 0 [31, 13, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [28, 21, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [25, 21, 61] (by decide)),(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 26, 22] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 26, 14] (by decide)),(m.upC 30 0 [31, 26, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 26, 14] (by decide))⟩,⟨(m.upC 30 0 [28, 26, 62] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩,⟨(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide)),(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))⟩⟩,⟨⟨(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide)),(m.upC 31 0 [30, 27, 23] (by decide))⟩,⟨(m.upC 31 0 [30, 27, 15] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 33 1 [35, 41, 1] (by decide)),⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)),(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩,⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 39, 3] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 35 1 [34, 39, 51] (by decide)),⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩,⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩,⟨⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 55, 7] (by decide))⟩,⟨(m.upC 39 0 [35, 47, 7] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 41 0 [40, 43, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 0 [43, 33, 9] (by decide)),(m.upC 41 0 [45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 42 (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 47, 13] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 45 0 [44, 41, 13] (by decide)),⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 44, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 46 1 [44, 42, 14] (by decide)),⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.sepC 47 (by decide))⟩,⟨(m.upC 47 0 [46, 45, 39] (by decide)),(m.upC 47 0 [46, 39, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [46, 45, 63] (by decide)),(m.upC 47 1 [46, 43, 63] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [46, 39, 63] (by decide)),(m.upC 47 1 [46, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [45, 39, 63] (by decide)),(m.upC 47 1 [43, 39, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 47 1 [43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩,⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 49 1 [48, 33, 17] (by decide)),⟨(m.upC 49 1 [51, 53, 33] (by decide)),(m.upC 49 1 [53, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [48, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩,⟨⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),(m.sepC 52 (by decide))⟩,⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 49] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 22] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [52, 50, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.sepC 55 (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 51] (by decide)),(m.upC 55 1 [54, 53, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [54, 51, 63] (by decide)),(m.upC 55 1 [54, 63, 39] (by decide))⟩,⟨(m.upC 55 1 [54, 63, 23] (by decide)),(m.upC 55 1 [53, 51, 63] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [53, 51, 39] (by decide)),(m.upC 55 1 [53, 63, 23] (by decide))⟩,⟨(m.upC 55 1 [51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [59, 56, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 59 0 [58, 43, 27] (by decide))⟩,⟨(m.upC 59 0 [51, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩,⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩,⟨⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [60, 63, 29] (by decide))⟩⟩,⟨⟨(m.upC 61 1 [63, 53, 29] (by decide)),(m.upC 61 1 [63, 45, 29] (by decide))⟩,⟨(m.upC 61 1 [53, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 62 1 [63, 60, 54] (by decide)),(m.upC 62 1 [63, 58, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 62 1 [63, 54, 46] (by decide)),(m.upC 62 1 [63, 54, 30] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)),⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [62, 61, 55] (by decide)),(m.upC 63 1 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 1 [62, 55, 47] (by decide)),(m.upC 63 1 [61, 55, 47] (by decide))⟩⟩,⟨⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)),(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))⟩,⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)),(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 3 0 (by decide)),⟨(m.bitC 3 1 (by decide)),(m.bitC 3 2 (by decide))⟩⟩,⟨⟨(m.bitC 6 1 (by decide)),(m.bitC 6 2 (by decide))⟩,⟨(m.bitC 6 5 (by decide)),(m.bitC 7 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 7 5 (by decide)),(m.bitC 8 0 (by decide))⟩,⟨(m.bitC 10 1 (by decide)),(m.bitC 13 1 (by decide))⟩⟩,⟨⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩,⟨(m.bitC 14 5 (by decide)),(m.bitC 17 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 20 1 (by decide)),(m.bitC 20 5 (by decide))⟩,⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩⟩,⟨⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 22 0 (by decide)),(m.bitC 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 22 5 (by decide)),(m.bitC 24 3 (by decide))⟩,⟨(m.bitC 26 0 (by decide)),(m.bitC 26 2 (by decide))⟩⟩,⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩,⟨(m.bitC 28 2 (by decide)),(m.bitC 28 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 28 4 (by decide)),(m.bitC 28 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩⟩,⟨⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩,⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 2 (by decide)),(m.bitC 33 5 (by decide))⟩⟩,⟨⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),(m.bitC 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),(m.bitC 36 5 (by decide))⟩⟩,⟨⟨(m.bitC 39 0 (by decide)),(m.bitC 39 1 (by decide))⟩,⟨(m.bitC 39 2 (by decide)),(m.bitC 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 41 5 (by decide)),(m.bitC 46 2 (by decide))⟩⟩,⟨⟨(m.conC 4 (by decide)),(m.bitC 47 1 (by decide))⟩,⟨(m.bitC 47 3 (by decide)),(m.bitC 47 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.conC 10 (by decide)),⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩,⟨⟨(m.bitC 52 0 (by decide)),(m.bitC 52 3 (by decide))⟩,⟨(m.bitC 54 1 (by decide)),(m.bitC 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩,⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.bitC 55 5 (by decide)),(m.bitC 56 0 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 3 (by decide)),(m.bitC 62 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.unitC 32 0 (by decide)),⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩,⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 26 0 (by decide)),(m.pairC 2 1 26 0 (by decide))⟩,⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩,⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩,⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 26 0 (by decide)),(m.pairC 4 1 26 0 (by decide))⟩,⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩,⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩,⟨(m.pairC 7 0 26 0 (by decide)),(m.pairC 7 0 28 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 7 0 38 0 (by decide)),⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩,⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 14 0 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 26 0 (by decide))⟩,⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩,⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 19 0 21 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩,⟨(m.pairC 19 0 26 0 (by decide)),(m.pairC 19 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 41 0 (by decide))⟩,⟨(m.pairC 19 0 47 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 55 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩,⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 26 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩,⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 22 0 26 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩,⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 26 0 28 0 (by decide))⟩,⟨(m.pairC 26 0 38 0 (by decide)),(m.pairC 26 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 41 0 (by decide)),(m.pairC 26 0 47 0 (by decide))⟩,⟨(m.pairC 26 0 49 0 (by decide)),(m.pairC 26 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 61 0 (by decide)),(m.pairC 26 0 62 0 (by decide))⟩,⟨(m.pairC 28 0 47 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 28 0 55 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩,⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩,⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,46181904453642,81366276542475,151738241945612,151742536912909,327691245096974,433244361363471,327692318838800,362876690927633,433245435105298,362878838411283,433247582588948,59379802542102,332092513292311,340888606314520,464033908625434,393666775060507,464035519238172,94567933251613,367281180872734,376077273894943,376077810765856,393669996810273,499223113076770,393671070552099,57720213541,62015180838,53959954471,62015639592,62013018153,178140481753131,230917039886380,195734815412269,230919187501102,178140479787055,230921334984752,230917037920305,459649822396466,477242008440883,442056560644149,477244156055606,512428528144439,459649820430392,512430675628089,512426378563642,398961164933269543421546556,58794086461,63089053758,55033827391,63089512512,63086891073,34536232497912903700547,178141555494980,178141553659973,204529834561606,204529832726599,459650896138312,521224621297737,459650894303306,486039175204939,521223547293772,450852653797453,521227842523214,486039173369935,521223545458768,21745864786,25503961172,29798928470,21206896728,208930563919961,477245766996058,490440443531355,543217001664604,477245765029981,208932176760926,208931637792863,490440978436192,481642737930337,34536448719079703908450,244119770468451,244119233466468,244119231500389,525629111111782,512434432610408,525628574109801,543222907768938,525628572143723,244120305373292,525630184984685,552018464051310,521231599505519,525629647851632,525629646016625,31947657330,33021399155,31410196596,31409672309,31408623734,33021464695,31947067512,31946543225,31945494650,33020809339,33020285052,26577834110,26576785535,3664450022650534889795930886272,66311590017,67385331842,65774129283,65773604996,65772556421,67385397382,66311000199,66310475912,66309427337,67384742026,67384217739,67383169164,60941766797,60940718222,56645750927,302267762492004626020765840,274910391472273,266113224183954,266113223659667,274909317206164,274909316681877,257312835670166,556418657849495,556418656276633,538822176313498,538822175264923,538817880297628,279308438048925,266113761120414,266113760596127,266113759547552,279307900653729,279307900129442,279307899080867,560817241297060,560817240772773,279309511921830,274910928015527,274910927491240,274910926442665,279308972953770,270508584964267,270504289996972,556420268658861,556420268134574,556420267085999,560818315169968,560818314645681,560818313597106,552017925607603,552013630640308,4107749085576597686,379611858025047785011482808,290175846595386507745562810,33945864616760112255165,295012731564574974149791935,162181069680248262223061613017412341957,2525699939344351588941450088647,27451673835331179581642,295005647204103767823323341,311907879299243541086212308,23909610725211147210965,2416152791,4026765529,6174249178,36780085468,38390698206,40538181856,44833149154,3490025700,4026896614,7248122088,11543089386,37853958380,38390829294,41612054768,45907022066,129757137703155,129756063437044,129756062912757,411265941475574,398071264547063,398071264022776,411265404080377,411265403556090,391704363136410020340699387,391706724319651455163306236,33650680691584670011645,31289353326164871090430,33650536567599693697279,33650680682787769553152,33650680691583862575361,394124871286943072905269506,33945864629959086248195,191337842970884,186939257491717,472847183614214,481643276636423,468448598135048,481643813507337,472846644646154,226526510551307,235322603573516,222127925072141,508035851194638,516831944216847,503637265715472,508035312226577,516831405248786,2525699939344351588937154498835,220050179073383096072573204,110874169621,86178107670,26714110299565811962136,37635807919851809476890,257527913381994995692802334,2079954478262363281442927644971,2079965361398734984301899256108,276870726549865660946780464,116241502564,168165922263658681007539526807749661060,111947911558,110876397959,114094936456,473913975381508598435877257,2476177510334555939557612818826,494455678061052546466845068,2297839181240535331792960917901,23041778044314926414897535674814863,2367220645020199975997378335120,295012731600610359648588178,2060145022143449308805405741459,2139382855178826834701491671444,2436553755900015486631912182165,116241895830,116243075480,2060145021258005580073207730585,291385511383846930658562459,461828554846805749273661853,295010370147117758516138399,278084965896596592349352353,19797493857452180284986300823703974,2228553225847193157073919119784,291386101679666085457367466,126291426936989628764777006963582243245,113023685039,102284235184,110874038705,102284431794,113021522355,110337495476,1862087914042038434918423728566,478750269027835068952154551,484784271504135513069195705,102285480379,3819501137640591805,2198811231504886504404969623999,113022505408,27747218134252147839426,3783299521305122794240196153795,470287788290532664729211335,105505984968,1938474340153056681989179226570437772317130,470277161668759962972721611,67797605706495997883648211980384342479,102283776464,680645826161727554313344698854611398824402,102823268819,461828407236833154376339925,10304702164991478401066422056653272,111948763609,102286004699,111950074332,3793203041324257920268678074846,3783299521305122734857978089951,2139382855178826834700954407392,3525801946881099906468214346209,4060590826956706340654743359970,3525797111177821447951515521507,113560752612,2228539926482603772240298643941,284125610047548079492993511,2357267556681259363553881133544,1881880445346907620353327534569,101211345386,34536232493505190302190,302259054439693164347757040,1733320387077744297390018793969,302266581756288516842918386,37192671561571062813172,24339961175909654795021939850646006,25475914766626949163754738743677432,23041728504950476403144989771960826,696982703330798953933988280747377105998335]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1770475755791997292893551311478150507990800445944933901188526997955435891895709193345059640246039246906231731704098125707265103373244236874683879143590274723639049737700637826065072819093222915858693351569987894065348827684924971465890104952806833658100164914576550684062256159287104427588822609233443237099237782016344893655089157346152360742285788032725163843671622563125586038417038602416886937555409613597331817992730325815862029266823114894485943197759282473089091529417416937920983477606673926339277455969842647057287845183806581062135863271165993681222189081542005854743035845859958479992273056303791865992939828638698203006707862017617009774060635969820867113594899537808633447771416912831285090051351416022529039235265681391744376766917207410772394709634369729470234206345720053579910411713889073033206969131254683039114044545610116598892018435717890991236728688799972101771842122563827311157475020238496480303202169040580987142823968682220744085578346003347704635750287857132619689474026258371057012733195342368034267015951835727651354628515482983787600836573245062055770820209469264660840357173763059292905250224251020708786615805373430005750301962165199960268454961745581051698796712149175324275821303992952862448474938840608127807082650915466774857384741939348035461995670794071104534704762758146201205886969258252484743980909546942007543985057594772430040928154774740504077867867630079928890214262864948073027917921448616524170408553012105643999246915555996846268316185141518619623290456284974324258361354540297679953733490963144496917656102005088752034968602399316425395775121671543714834347757890871379234299407133935906538447876389908436818942831599609556589244536445943928275077863399739642483910623912007572498597689164354650384570534809021765445969347325114562020445820231222763215060973151034560467516659128878197639215391673196671568552966311847647892807313368980963725756610076841872063677803054911500415780640834921723576515828432497632573481757675431271512195920817975497367103457375861329995302244714391355051060850620025889803743701113898582561134085872627701016314498225797348100178839049148199128333705891692783351537473697677495465011051953463770055217032148281999129145833564565385694783732197788774312678081114082625553612509746407611184661404302305958152978276058207549276585093282711039124159915209719420966904201060058075147318316129665776324322026340231102628701230990091785191791552440053338674496502606227484834489839604978504945606194466926833642180524020644136051743892046946502238884661376074760889558380148013880521051381205196078302210423068495284685256977518467459114303727798493946115415431329683048944875559166174497423129954343622633711422917587195984453812846985769584861744136755960122456661672984298125770157518372560300755932788413446082863930301956603745991780757340343981963342627228445317709049387799099255581970009077808509523530763265349871781438977672038020361902550049987702604879113825453587487641205321563488868768326458355871410714602642083305211042640584717629216642255280380237679021426627622545976584902394612107260715898297065764079808599594631456677182035109753817424487316420900212774587039552071244377741196050321851080366545107238078693929859907192074368329909351910849161462387544109894182884908530065115610849181015210576596801369303566217102808722871549186661982190928902289258212293968080165761749406251539880675466518490780910923935900052081318506659364000905100078190665833359172061188152536871525017311600199843143378443297095443374502586312710167995017040168097797408635504354727213121029989259914670336511796074654872789960190078820362549403361844046200968659357759548434592567137821670736899289718463478289576577731799947335715638728379665553588765135359293500534316787690401081241949351199709999864085153564408279400546498304937007019146629136692892594980313542884754934097064062123479900788690653408651505336047506269341504022806236414527339942508576427465811895911783361462156824136834869095969769683173798392805108113056085427669806297500197971889952485530632176096776966926612418132707195879858269412563105293193051536372376011778)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [30830530399284500837764638853992960,3109780340941191454815375233537,308312391481982579375968770,3773395991840173693417729036803,70456386216624323759461067773664432647,23041728506159402222755218484400648,111946928649,115170382346,461828554846790351815905804,3367340786149004507199608328717,30992789678531565930422283925426702,30830520495764186554687255288386064,479948568225676996370371090,479958604479581744309408276,70457359891139638563532955323616924183,110873776664,24339961175909507221069350174233113,2416735828444972180940004954652,114097164829,115168154142,37635771961429442105888,696981374102783355927101626065835537732129,227305210955793596409877027,116242879013,25475914766626949163759140548284966,24340010752750214684828251816759847,30830530399284500837764638585557544,28558900523671824005096054492926505,102283252267,3773352469772257303686535320108,3773352469772257303688145932845,25475914764209097614608468057952817,30506011840789780536692826153062962,2080014525801965732134944946546010033033784,3763492480381408725488492253755,3109780340941191465814249509436,25962752021863695313034906650448445,3763492480381300654491941311039,25962752096817538850997489246409281,111947452994,3179160593728676871368181158468,30551087072691007296069,162184964378319173067663356096038965830,3763492480381408776077034000967,67798417171261757632956485501488140876,2476177510334501825987165655630,114094019151,305885979634672033417990736,302259497341767517918794321,23041411592298500866392150830879314,3793203032468739777816115024467,2416716485041508486718147039828,37339633152170875228758,24583548243775866126092999677252189,19148902413385763214680613261283934,295005647150053978173772383,295005647150034184015811168,3179183563614613658072440443490,23041728506159402222755220095013475,305893801864919384413311590,34831632655246777520744,89162305536274352924797408027353074786263606530668,25475944477188039748974511996179053,111949288046,18824344290380910050531342291866225,297428516934256594264887923,30830530401702795198825277953577588,3783299521305122770042350178933,32470161148251430589047,3654553748068777187027413111434,379620269776376397172642443,37192743713720954688146,85080896283817780883480220993607144087,30992789678531565930450872033055401,5709682307680071592390374242083761383137514154,85080734054267234404707669726008054451,85080896432399606458927044153314349752,14767386928127691051265065118601915,28383405307590393429726984178015800687803267981006590600936443423247733463,220049293773782746894963416,23909826915584906826458,418008982860701407760378201964063194769824673197325062944314036976,4576057476125528820,37487134778853996598006,295011108088938300936131319,29856974733472189105270564448539384,5709682305020641520207701185381106246522671867,2545476756236518946122540258045,220047818034256850130506494,33649779844097590301440,35420667275173707649794,26861378024972473799428,1802636564730466494974699279109,20284846164662158320711406885868296,50825301115088765229219138337044281819496283961479383418376984,422945898585971102193651925350417342169160278104650546746748048165,11240876971377298479925766101112900486987944747,696982702356688631741398027796764844823391,37487062721259958670182,11330150730903740161253593622733782159062963049,20284846158615905638880020959695724,220050178208687569570337645,220045750990090086726931310,748378731325115825913916559541245886571059761807725425,51628745479588748362146799048092001025944822215933163572466581,33059484033738884518807,20122527447360128641001240997893019,288967363785980987213878173,1361288325845743537990507529104133618471848,4540129834176254890,23909772878986988360619,32321614270791040504749,3783299521305050712447506158510,267197991665234738759734191,696981373615698460698393135481845781009349,37191986873674107360199,1383066400898328256681942122172192216880080,232516856212378981362123209591471378747159657577800108562504374349922292732905,232516856266313693678299475758044305082764503152210058527734661642441568195574,220047818034256850130506743,307094018911567442941350904,5797069808886324050347281739595687177316859146347640730268432152794111]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 138086399663973097980459462710370460886398556973598898815147789593412771218926445405288179633650222002870565197276446749466703259091815433615991910428959065718828648680924749726230498487000392757843368142560665376849264545351246735633908095704742700950443426055666950825435954213061263903153327300037168225698497165099526247658946454680704592659088125665542956299400749047607386642329254763754746272293600582505134750586709898036355739025369449878992480170720712256566424339344024671297209703867388006847041277009852172192424507707135359201642344129283266432773834945093593521909204395378194315206253479766791574055416250820470265354451906733844364634357339497081928220536974305083418075084164181541961841937512421508081471425701086899208974627665162835050401067073206806711936271785099206463217248461010996201003349533301592913999845630888104929873880893877616193820815984228098878153737948836194116768410274184694998533678619540678128832252463703324353376724067401284394667209772449301667326091535534268708037140253743952994883344371212836588792999117445648657563738477765187577182125964415046749856543928715659354373972077843762268849491064029030889475605673710582950505993467036684451660795442193344891823499750177959786140100885297648935255869633834276824822918604995340243551178116828807715662396580840080562842985557414509287627642323648667526567317075090158789456473667750087460125044759828213862722844930532452822237070221161086365383281412020259213092287455963094700254413002529863812163710145866678575257290223593590389576571084233436452801494117784043795297199995439006084614719636246826730255280975232468022841178850097123024003500292896626592187260942707692736880183853602547921182041861045806394727817488834553786956157295039248966781895165183107567960065052512933833018293689393493280979692151064513824009742422822586339161617275095441557799171642387905541516317175465974786353977024285410547538724362704739768129093444857063790724090986516702547928401950123505171441256397603465344768487049061084948583578463049770914346753391518530172985749455009725552009102593775142675658349568859559424803717661624077416913895375135826625323793214397535927296129563514089654022378945029490097239935012003631345807037798544925961606883011460960985626150015786068119349158500129800532205230221977706269012117388976946141888800782776195668390195550825429997639210200001741757284425090189222316077240463113541948587950608885297215558610967634770487587599061358355572382774304837206370365788146851620428137468348785579410983725717164002927698597146857220795936110889711720235829293413119008205898664032480344365513297743584908166684530205307854438036360009526490050309387467050663618421298943196835828880646518573153115011061975018316243091692739638046196671262509276934719950432088470701440605054273090318464242411774960903566256042904618104873189508556356233718698760793262140886270462909365520254336579951309088690567326429752152865273102593003512215579915658762257771026054561946908536060053900040554651941161613111097722085640655212067061023538806892326123622984199451816499733249787150428845024066222679873437861263835462249759454174694658096197160305608953464637272454013506295113203832528693102748936957899705582133190925603853271393269274705439718808766130905690719284829139552203696788966565057025547799322599327296237261769375276020162618021618439646035971062)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3763492480381300700669818606653,24339961183164980600127593654916392,696970071039894946381681397786508253992233,302259497323733320948094254,696982703574187872805471228394173193688373,156867403239209395441178988403123950902,422944492171759682137750850194726272307630282081650408401983673797,3169357424292756897250105365958,37191554706249824998856,34240472037204135482826,270826244341085788651361739,3773395996563116707419159270860,3763492480676610709047746139597,37486702611429177890255,470287197922664710911759825,459410703171527897864082899,2416724952245188739340851320279,2416724951802412891149093475800,18986494603094205367022817596184025,168831428945128099163115377104409892314,159526751795472829087719522888234866139,20690504207054356540342052564276700,18661936430518818157554754066879965,159525534603277172715583312517041788382,160190878965997854998831630681204626911,168830130712437795253382493791621780960,148890493642899186700418055929522329057,152878826756471169056552590804285953506,160190878817406362739896945893925754341,3763492480381408751883483223527,30108185147923100734952,32173968282603196323305,32174472685761461818858,34535655966782998517227,33945288098829181195756,27451890065298370401773,34535655962384952006126,25385530408289024742895,30107896891158669956592,30108185147923906336241,31584104822205691008498,406215605132538870822868467,442485446296811935570007540,360275538129070279925765621,442483380261475680100226550,336094069753274360757032439,319167042423477278177629688,423142632894712303955416569,308303831273901293110203898,253902021312832249476519419,406215605402765844656952828,406213243949297436000261629,1257898213499540007081870235134,3763491271455481050856539723263]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1644765931390242224704331549327817425284414881806164664438176924582098522099876526215819789447434862013679097404866875638149585915279072190718455612898309670788021602483756765267874214993107209619858368420155998899574612862237210113194592391319392603356985039670628144297449150942654923856787918773329460520932773791139711443791234619123808552742033085673300043120588312527479876707429506324755909508169513582437475595427841985986786973435070878196466117154024086801369736701823540258601918451454176498229052992051477989373513238014291381550049166196115570181938650924833959728406252162877986087984538688572124762612910575698894336125225631120488526690806562183163106029673432147399097217918712701745604113315402735541286536702654657155460094741988606067125071355455380623487494525214363290128168419160945424887470729739434135125577377114123394215722474338855454043769395583235989119312249928042805363329888269868982315319745291388909534871080844597871753535037535235383848857312494074235548114108823808543458118789671292707613589018149227114372861486829335934912949341434133471249508866401828837655594372124435768800540971321607753768135839984493351816150655481364547314708214540467706969581939969616440994763903306235703587513071941063207658616599525963324541236960264135226738738326271706770708728468952117841256868428250786637995250016732890873451981295537281832551760846504521198223471995951399417692578526205171000945204456149439594445835297202012304610057858628688525447718808094730580000754624303797484107478089559002016976303526028587403860601897201842937220655518514820420926411757792115068376260174098279366234571577467220726794115637300874756232931037310191594348449899612967510323153334016137361500390625206025649678163642486477095678191859824276895754594556599922605250660252087359017354650746415534654805333560167250055777756787770293194465836802820592869857677044955902348311630681391688426353469617356615949140246227086673081525741957233201350596679006498927341321289752826922977299890344110171415395965927274923943196204564015515038742513661453087243667872893289386849889106311499172865386637999798574466135201628000277449691844290033739899986257525466266818564131164580559312696691112461921326500318092782029114432098656484398337274984466309792196619448653813249007414263894265830184874176941021641936437284015815599054844028806360485856589792641227902893983665336663156490970860081677839826879198737055708789317230920191293256288703237680593014342783728908694115401202508928957699554278829499275175941078171144308747325750010328519645903229630376539637634371274414608702829973000319189674632553839639636952287668772607027259618412781326686310840907402541985365957090043835727186277872919265685210293171128212422229351721852491093091040081426278169048002489889214664622628021709462787895737612952584976870074530760239805581637071863314543364868584679409206794479291874371168281558994531376864769251175801270997003815305308776754469470650869737988957400542400684720821967295481479829518740077750814838053669167487300143468)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3723878398533908730530352502272,3109856503562975099229216085505,236630168396478300677392952305434891778,10385831787687244639828752843970057,3961478251380684828893663270410,493256788495342665231177227,493257378863210619048629772,4090253029095270880087980480014,4090301394983969988251246466576,4090301396164705704361229620754,4209143638755366494641562392084,113023030805,105504937494,475112864947218479671547416,475123491568991181428037146,106577565211,106579531292,489619974782594029768021534,109798987295,109799904800,18986494603094205673267592257377825,18986494603094205529152404181521954,18986494603094205276950825048774179,18986494603094205817382780333233700,18986494603094205421066013124630053,18986494603094205457094810143594022,18986494603094205961497968409089575,18986494603094205060654895483557416,18986494603094205312979622067738153,18986494603094205060654895485097514,155537363788547735679313214976246093355,168830941959287410063934346691086161452,155537363788547731252094637285952722477,30255578934535570724398,34682797512225863112239,4863988760683451954,1802651073611387459984517010997,1802631728732238289662251931192,1802651071545352123729047230011,32470161148247404025405,1361289658968427483037304310827678196078145,2416677798529620899475105158723,35420883269812655396421,37487135036140255417930,2228560484715782065343349692007,24795342688717003560572,1802636564730466494974699279997,305893801810869576514279044,18661936430518818752029904879785612,18824175905145320743450195210147469,2416750342639167902335458449044,127827554275181783335891802972256937324013816290053411363486359052176465008399059424941771,51227280873332365832100137763593647769404817846525737358366429,3819512132756707132,2525695107773648276458404779837,93181747276592363107088820749168635595801889642302,2416739461273719756116578146115,28383324403065612925601328399641316945695550849115635499323509081933518660,4576066273292425030,155536227805250083629961080395519530846,20447046011897116604632826269276014,34240327906621554661232,220051213280179667255105393,220049293773782746894964594,25680461966938727684001,2228560484715800079741590738879,504140958497269177328211906,28383351379469134362020266964538483432219074964977526767054323772818364360,28383405304300991007818798162877992471767900207472576166406199177404225526,167502525477800362327216208234809530361,27451007124446385707002,10437957580782038672342255795430791520056023036,295011698492852656843921406,295005647150053978174953471]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 235512383569655715437359363824967547670558063158937496403553317371295315981250591602539835368631468146053809299796705313846017019370055181387096393469003857831897456411639448900642552666596370009087446232841644612031851550445003224768571383181857573285130815382456923786186237350642940407706165952649424618566957033391457652180773622873368971415481994499982451761837647902416873572368650480398832917156519004213148569630404119293886266866859213516302888366841720918086296067753187926035636616353601185679438430981361400609945414057535801651507703688632552385688388737690513407595123016955301150804413054845351039542541509683503985089370239458332621801041402335982789597005682780238914040436474807652620338364585960276771122732307789003420584658465947527273813520646909942476904995390870781700513205996224128136450566073267367603241027178472366211424544445079769766301528305843978905054823549669456272211977512157062186401768259580659869187763395406021928683975859968945026195295497478019128634836075915647468141513824733276645481540700523854544655870516396391997817423798563624252563753420968365923523117295268615141372086342257764611081645954444912202994162003016197815368832988450744009444639418785634021439981087015642420699958289372305469183464283344881221531977622976217611155792819136914949009030238798537494057180566006399305232932840784114034767118136619649947191385201157689282080216322676022010793126818461926966064694800626886675220243096625588179942466765790815986026360551666332046125991606528468260122941055852367139814203154452087042019680965509113931148998240163374822452625976298739627797017342308472418315214958655695696538476316731981637289994603044233376068686515604963311755807564096078484346168832708224380930385286271579925097889542337364139967047189250485164286964662152325316763431395864823900203756945542056360651448103653544456473506112568500043764523269220225557544310770065480572439571165211306802717595996300180859465282933478483687823816913692707084031440057915694934023133175701250552408966281159245644856097670217385920354369561665540334072738096220725754585014940866290570724955382485775236325927020317964558743062232781485044194805100774570281850181672565649386330921398681002465880338262468705613803855311673949000095876229024019033882606009352227360175359629445740430370026172243270924339618704051003369976079584872213260914558229973526223781379572148175890483602330951404785301714847294420431458034579965476998653654777511234343912747083138258900713667483738586953320121205493961326698355627452071210505270410122799758251106154876679400704214238621066381662666475756117306214508219391964392153049084465737614912769066189239426546309232526516362796370968855859943446910768498768396130642726025828975132211769888049152234767216135714858664038143725256079666020042650417987605393001569394436660934738934048548593807273719688675482476992033001034723486544190271634272712578727948862492192369912875530686638358136796103459506228643169079538577375484456463794254154087834276649246661118408131332287095781183474475690525769519033085547254545906095801916024050480056727798687032138833303129161808967437385576809467063956818122)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [302267467019820483630143498,26861594155954623846412,2416739461273719753907621894163,27156778182317086840853,2525624985795799388758018594841,308312391481982578569746513,26714110365535969745127,3763492480381408725488223820011,308303831273901288814614764,2238410805652363463629657446637,388084079814264776556419310,295012731564508993519982831,2357267556681259372352659101936,85080896313483610685307660605617281267,85080896313483610685307660606423374068,411048357058066173695498486,308312391481967185406957815,218840368692951995351570681,2228558066273847025726294825210,82961168328381060406225802022406666109332215435674762870921472,3367337156862788462685952022785,304684285551311819914483971,102285613317,2387020430027524740010880538886,10304702164988673919436088834693384,2416730997464582686614689028361,3763492480381300674281539541260,3109856503120181183861853427981,29856974723800044570495395517995278,3921925832277013384419533461777,32616654085183168977170,3109852882245806566348700850451,3109858921414632362678089488663,154873642315713040821554934496783800604,4107742508908419357,275661947511497510402857247,2228535091960079097015898347809,10616189293869963255252617551885135357002160420,706468344150095530475018634024699866786712925371144491,2228558065830944903022669633837,25475914766627096899847911732517166,2416724951802412882353000192303,89161859379798293406397335823537130586033643886896,1018245814719640580326383838387067753896244,34831632655242214119734,89162127075863596989935071033858099925090331040056,84045845265893752219349820300838043052238914230585,144902403838970759008202095724251093306,32764840562511371802940,2357267556533577324573147830589,1388516235843771160088723427646095597803838,754363215110024076159691176004872484721534190566709574,160191203375574103013817397877350799688,23041728512206245164304390127393098,158197361104602996403881832455363664208,3109856503562993133419739552081,28042438110221288937811,227305653569584767202826581,272040040677724198036314454,25680714168521618856280,35420883505112438839644,2357324384901662488107598420317,14929656121781454110424799922887008,3763492480381156550297638574433,37192905966481298561379,2416720116099134423836301367652,2297859734160186512993977932133,10616189293870044434405005771679375957904103782,304684728399169200084916585,3109856503120091105275994413418,1822460533715284624886612662636,34481304692310739782954165007096174,20852842772501821809555395412171119,273244834714925284021344624,23041728512206245164304391738005873,37634727000958949562739,85080734083981415483268999769270229365,3763488853161210035830299433335,10304672454430092956116870290119032,152879475833192567167138325913099082112,15416493386690639870343116580034948,422944492147350503885765796897773808206332580011378686314888993158,23909772878988867475847,2387033729982806295956517427593,32617663014660034664842,3763492480676610709049088317835,3763492480381408725489834432908,2822654423304230979103673424269,30506011840789780536712614946052494,30506011840789780536712617361971599,2337456890013122232409830594961,577178715886279451109385750502753301633427,83086161844304760256977487909752543640,19797493857452180447155474391046556,3763491271455481086042254514591,3109856504005751019983640271264,696981374102783336583550101968689448753570,291377836529332188116949413,229723357652873638582655403,168830130712432954827251163645521729964,25962752060549764298615998326020526,26860891581219151321522,26860891581219151321526,120972892153072682377504250757920889272,3763492480381156539303864474041,295005647150023188899535291,2387032521352044518912463149500,2387032521352242679496432884157,20852822935234505527828168246827455,411063852395152285389953472,116986019511631773278714811225905174978,549962108707949380422198944963818795702729,479958309151519384916859338,24339961183164980600127596876306891,9087618902005669670419954672146893,2228552017806835285576793921999,2476144861367676229619079420368,272040631477986096472168916,302267762492004611255802325,285334093019179959473773014,305893063778893483495561688,2545511824531678258694675143129,374785747035484401603123674,295005647204103770776639963,1187025868712297295515170489519826831972829,284125314881608709078587870,257528356446190115056556511,67797524626382444011397843746247809505,34978125583382422362594,307104349142302925967628771,256319134469677043489348068,33060384707474399074790,287758586387072645086878184,1260165177169609706096111527340017896493736958324054506,470299004127119853364124140,3763492480380742148762907875821,40641149253296855611444515388341057109246990179180520415847362124650256888,302259497323733325242538489,2268149173217337386396398393850,4090256657200949340478120761853,243021246520722781740603903]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 252721981355633979007647978836121740368354988788600673335135007618611387062417303024011703649674205937113626359781718308266742542408091980762681131722403880391884098878276019280653597693292696766914388348983504281939631543122210692944157822027076630183597453063822086709539423120252004308646068101308329934604942846545624432536181658906775568938898372254743962554425790475904475723254109180826369199169690214030908450175140939230684477357218846576454103971171205399271189046143948860197987620852058836388119320868707815833247238490898941672046731476931170124851564918791224912360157195790476994153529730530539009140927182634932241102413551511782497900160725772385443448770167397490338594308789722411366269603481020626762224020981339263269187291648382342630244969688803187209700009591379470018822712476730920580891270504133379951957556310922754595314815839353769224864797330751312757900577270232086973179432380248959175167114478874256384382531233589112191422921590213767987040437686652446986388386701008071142719853590282856929508337734372306267381787824101725000829552852674672332556456124200787759092812397311313935897546863617273042596730209276385856401561027484006349940711717194080794139804140191613845491998114220500841905791296283465795215513992396991086593703586077597515544631592552383177530174783358859397806098033708030745779338129592528199555914911459193876563720622235136025491509690956733540996422179042480632954633724851850387225552463666231672883727124885087518830896664281197810223354275415836560812059050231137538075025838925756773900660097867182721724813096902618510103580113359739542476767243325708726828753648343863767359848786214031105716059583205852834636769990417795199150504218971875049215721301694045471154557336293049626374451042343536172759891531546694047790904214679015049338056980773066052585871384853508650756207935396216336413816977210613322262578009646908910670011341905961294127513397270156207105770511780758961173801211747449503864230553693028319561005352623186486256021619074645307024375304563833383236168693589121772146810869227390911543207314222597295518731959802198240787179692140367071265488553311747715742742233244771345444140583270258684734650258111050444918166908415844269720344772520427928179503224001555666088779971873860388358216441561394612707125720777494140510819416916757711884440920008808443047002536136731843101933484620344294267312489334074747775520734855441002167006553145285142255174044620893652707160646362225510948791396187571291995376424768681461364055024540386210097760936762901363462263945274299883108094111908993553162664372963032470297275898520270058232865927572305413593235069235134480667722657539628039382065137060286788145852344797710278668345705907841623642257792090169669533065215680007830396625924125543115395581618663368557648481381772262785965500867917120879044935432380945241603628659951707922606317395606374988611855191099599146177048101707166856886288485207524040702735634397481027785850364584922556501687318910452347973903726407291163928476166922385605905817126271652760171130991652907667143586551294311669065958926268940227926783216685251070144603029920007853600207921703555194591088438738367812743265180246771581884575671471198370203949856676592685177182602873552490576137354112712683586066105959441859107233915676286668206277308322018646445803366025563539617629348041683023562455380422448392074227181190395313832071379059473419257080119168423354436537234754923831445727492705399867301311029475839838557533354559663419116919219656815010360431479720)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [308312391481989175639513606,33797822254624552360459,276871759909884328860097036,411063853421981797330885133,273244834714931881091111438,15416473566350498960768513977293331,227305210955813386277001748,37192960029470452226582,30698553024673011178008,37488323869908681136665,680645826161727554313344410589044968659483,26861720371111921392156,18905483822639405971010778801412638,37635645810052944599583,35421856282648058960416,170824702882753539029040451122945104418,120972892063934954919858797819310414375,459410703171512495842433576,308303831273890294772242985,379621155166037737070303786,295004614078322860752017963,272039746358481350119561772,272040041236183747312163373,459410555597559907776633390,291384329711228145885452849,499298908349725261288806962,264782796915679820830972467,2456363213789078203247221774900,4209143639198070324804252408373,1881896165367509749794790808118,2971186667866548685143282326071,3723869935610413561351290264120,2812711000024906160495431031353,1109328479248702872074074790459,3723878398533908750318340184636,2812711000024906160493820418621,88066090094403686442248579329683409186028866968126,85080896432395979681468193672747457087,85080734083947566003203784101304638016,70456386216586847059251190246918003265,249922448552422045979533735536020298306,14274186705065594804948363146619334659224279619,4961077789709088819756410569849516814822457746616255908024007530781252,23041728506159402204740819974920773,8118456822332903153371197981636610525114178180,14767386913618810256383251875896011,211586961295173613380836044,276871612173769171545463562,276871612173775768615230219,19797493857452180447151076344535823,2297839181240535281210862246672,730416145005403795846176535113824627372405308174146350,9991724871501740651319297984658982154647018290,2436534410725430145565474986803,2228535090779325331316591237991,66506398337543828101017669029126883659832185756531,703458014412954502297121877723697428516160737677057007,6204242429995588031491986762859308154044037360168205556728,721436678276593152429916836617142150405930279845436412,18256347677705395673207877080128511]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 468027745248440613551031018014233041231805654642211701165514237628567587206526528575941457691819490697129193868578209608155670822912509865059860330503197099667275122110383735631068640197785673666373454634468711313045992752056424972022349641470113852865621206260658878493996467892351825608993941107171711990511551909624747709215375740737104250779012055723900716010982377660231676087758935729636975242300597209586668678056194583810465222377547744518218833075646119339858232779674269351757013753558688839657125897018495722073157643785744590498647105192585932490698946218413251367276103751184902910658385276650704805700085559534368597883526775177516219240901400142494653273109758636328137089142302460440852347322826261824322130837314169830963170508427536889259608291146723010668911298177349752789612515768531872277711531908079391499266927496735015036510499316939341343405970621280233049200104142528886043464030728449456412670618059605229406922247176721770121706972639813392796591772825909679483056763538038273768506642020957081697409357779928919522049904227545391224193122020574775178225266293751749174260396393005214905408596548467584302995766698618941243020138987024365318268579098898152134806872173307118944924424541589867876489803249763485527204196015581805120559020372114738195038291634300665228074326768091024653474050783178340483296589827149468310243259522025642898542426678143213197049175898056584383489982500741031218478952406268479397420349200067899833015298751604898367984636771071136399477236918970592607470118415666152375111994026916952193597682074471289368410017237628295348618147760156229589349141273385826851867620626920567144799181957451142390515750498035226524045412841235061825834474672057805329214449447753093654086454079826035545200747567355850381436402684481203897018812423278577542680672070013140953992583310317784444368705411126325818963875505136057432403018658999914485300444622916082235481912313778024931486726713682055914332749272286500511984727288317150770353778103942347991684166813877561869344093982430328506482048301366847845505237035407951194804003503155222192486562459541540269278841381461898728485352770552533888871285352310047975307176545049103969339538623883214524817844509775074256977595149401174367459535483185744594154811964831086969333415236102200811516716881811192078715163960080220613850192707096340585206531553081844731842406385721487985692672477219410658781506190799151397201041339297688129632382337279244573264087555334308475092293750449602151410233694659080409855162291266319049312776492144315799696692118223802251274815902811853869769319115431111011138483930685825594386953543822679282879501320033108637510597210731283788357581701229965807521827080434797020467812828059393397185033163040251563410050550481092512127518554557327918034177525123390926362565998149066554178441067547390196088821410798755583118157280372354472141403280792435914441701875521579593717210496116842146450049308470085389834518081149083094113700735431444234775099936120336602273783831692798458614841746143064616683837475229287210102593883822316550125445256206232914829829973404788648840938)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [6302364036728338949182322321385322698257120753292390866128,220049293773782746894965973,37488107697126567353628,664549917868445585578775893060794537927330867172908328,461847149182795861154798892,2416730997464690779602815687981,149556162444942948226234209606048030031,688507950528908853887966483795178173441157355141897556,422945295861559947298032770463437262532888449862871923107646676314,51628966287656333127904272505895978951908771913012472576220583,430393531643407235837730217,19797890041790804217986280237178284,35420883443539787685297,1822460533715320677875035839922,461828554846755158048349620,89161859385244806254940966415187970405924448542135,1822466577016127052733388955064,9679525328424533792944472349766565555586506171,2525695107773648283055474548156,25975898278440523242942,10304583255039596334192866829475264,6302292207211332027737029991298636337921925934419988487619,3763492480381246611295070232004,379621450331966117467987397,2387025266911683102404143881670,276871169560024181851692487,37272306354354142867972021413906551431710042627529,220050179631829449866517963,37487819466750415642061,290169058301530614695239119,290175846847588086878772688,2971186667866800910915966475731,25962752021863695313034906113187284,85080896432393562271902303833058975191,252572792570564107244555602068406967768,276871759909884336914472409,2030447760270347919835995938269,696981373372557189079511717144487114218975,227305210955813391914638816,83086161844296297776240185505529601505,3763488853161210035821708484066,459410260377623521054334436,276871169560024183193869797,26860639256492567272934,28558900518836120726630940724338152,1792746345847420716211414244841,253902021709162212166835690,3109815400085126236027799641580,29856974723799454220597860818656750,3525789855851890215112350801393,544798489444948735128221274067882064110053227319467508,2226928778695765858231470824055212259614199,3783299521305122741461758975481,4209143639198070324807473798650,3109849250008075445639591140859,3783299521305104727055732284925,66503721834292113136683163677715235417592713846270,10127095743210578581193616844850460852772658104507421564415]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 2178089510832772200203074557991950183143794101722120013208290842809720250426147959248216086138589231469749970497649666325511757903394465914153268418064993969897174961092535210992512615976764114330991984629157421842026060195852699716275796867930807257255777600946860545685746041998305147309276744385577001794881312329133268588674511083963114818963418153287313522150037789054587403602776054525957920382502598570702618334115888824813215949838728682739940973230453277805712484500717378347326635751131579446283382937090520592914543709467767549065454982460772569579168347107746112634606274446802495380658677372032614993817350464467806525744013301383164019757541207290498010749713684766030018357387765011558677987500405479975606862086906597760827468613290238497504821231021600648434599672367811594432017201779849643178635120728850655432515173308775969289744885876353163098844807540053464719360506376516041752150416001444011373946193401472233100808737002466116039171242757548572024198018540845548267172940018646508891813037222664901241727540072707755376322732948587747137957327443797210477027653103835390644695928645529722046258070019872528584098313521359364019677548248826986931589413222646039916671111407073899617128523618693721755455515761325867160118891782177748817801237079151900369052176726420218900518664804974780783700817898795286620648842491932252259834184363066740886719899326788707097312809326553279894534523222704834925273090904845648569677196795831244291908415678048608193612719515598355002579471908730514535067422142085263786718501397820084412306777768961591434335024680583112205146841756083133759627910745408626642562829842698781179567262626462745687357686288005216252709109320308351458292297659848298630356856164782999126347309257868240726936409606264133931608767541543279227521630166415899084708525099773493225328886900919037387681673767687478328860581294284862020719666348955199815613823342137469412138123205158731473345345801472166507741071332668568517751361015335221819501714749088495736166479938182061291377502187854291295845578975159639494777020861578850928555267461083675658278832980137531175231773711606456023146584567552691511306443135073378075020299746525364344083126401991380587143192806204457121841551291555558397929175906633150375567048243693780356328664179737136758277780110958815696962693448132353176714268573635234071478753962421226007331831700006740573707752365955871169916108716924237685727028594744777101557857558879654468818427508809996911419871605763321552292896753193080142586595581914364659237356210469703360417104884368104076645741756850143201300406320515451938748499885663985871046519812581572681795588058824921127610356176146196329890348212768769498030868942263922716131340015436417967493591029929766928325297798690745952436861213142325716446006000911028011893605026748972544765434013675710016375176978331882143445317648048458703434278870823803746187389383102911185776181890203637526183134263651752154456886119400999959330049799376411111068376964981628379351425368668956752347726127788270247114295422533510245260794223618479665650570103097614)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [679629943005958498125533136349962422611624328276731557497498902016,261208067964331974060517604687639354881,258549611972762142314709990567078665730,266524979947471637552132832928760733187,269183435939041469297940447049321422340,263201909958058918699210711627149909509,258549611972811713144047386916168703494,261208067964381544889855001036729392647,271841891930611301043748061169882111496,263866523955901805806325218808200044041,2156150046376448385844831937997003633892874,10323434764320369284335941026970310185964971963315646569996,66503721856072843075654409252374150076143212043789,990982679855136695021031861555635107896846,2727381364006511329100789959992786882341120275271086817943779256529693096420711951,66503721856080819417283830644874828429859152403984,36560807723593878784278557735032871069152528106807552561520146,19797493857452180357076884233920024,56377825827973983313433,430406665797251917004545562,227304768017763045266857501,14767386945055604509447972808597023,2416686261453242200233012403754,2436557382677474330519436303915,2416686261453242209030447603244,162181069680249471591675178198050217520,33059159596418252840498,2991036027539935419265994530355,1822460534305670535827316448820,4040782583748739252703300099654,28558900518836120564490359022722632,168162108853729659971418827017508101709,26861594019615182003791,513810151120622790387408464,68299329870236274019969892926708523803833163619131361000103507,2456363207295680167516313984599,86238811503636784776779987505407054099945258524253,93179115478285524567639574595927544855989185191518,276870284008211258962714209,11463971551604790058553810532699351082895122031,31436620943808122166899,233954513050324844248396358249540525687,2416677798529620899475105619577,78929296081119725874214799703896669306022040215173,162180582872692704464125499089056636594,67237193746821277706045008043798410239314161868468,67237193774048519763393146943932635828465474248374,162180582872703585534407842293876465349,31436566948994058133323,1792741509553738363145053380432,2297839180797813474023931682645,212792345033652725940264790,1822452069758609631605758140247,3763492480381408787072150282073,307094018911567442941353818,706468344150095530475992239216575640267797258701676379,252571818856393613757007678943158771549,304676167236309387572977502,422944491019293103487426840873939703284831106465260847374441291618,51628966332569740390740602562516447395352157157347832942731108,85080734143368687593267697174912048998,5709671416650406791040807536913847425306730345,30992789678531565876379096182628202,84046380483778517441112760624511165143505017020268,291385805829104797376520046,295009337021345646195941231,459410260377588336681721712,15603897606244774690091790473262038936276644542896900915064278836450033460722956935106,1904778989943795739258825756836665571984693881169066509839404786766860663423442910,224887063087577519332564959,15603949491957476620306638148199939636774812742470658567891209153703708628114956263397,5068889625501159460432608266685544844002195136198277450499216333545454,29089690825793424232333650337309959566958616711799528816316190259899171372436012574378552192893578620497763919824222272299007]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1696580862168135256985553464882665561378528575203543463132839983567137513760209342199540945627811431342325110990271113529868747485509967007897051811604396206317756006536330573731832740928823263033504585594828224510536600994435056185462050937339329447144139454569054215716541072418601579521753486074441777386429163810082156775939607713414769286078446878383349871678518597155951304467292272672909645428279778189410888756900328836927933804288529881983336443515015787436378505033881592557181661907911103752119592227207444613543678837225686497706083420876481160278837269267913752534428161007343293167837653961013671286756251795663486436312716306446852111209905113123372248648108237457816466733486111426409612565383381661861434627108607912111404449969958252324941492991482832448144417019416601815226002642517269030846958682613861148584421813824802285776380411119781221804055164044014681491803557749184003935810967727679545578944235636395226167608302297352661143496049868326049442907818231535472993171920414652069676965052431060365528125370571308745178795171813457371715443946617348878758760838711551403756448274960947395468327598369996449890396977181710938653635665305875195965101494634938849709389793517578147514968367946690631949149763729246746539573455844765050519122449326826853783586598703058622266875707660455421896603266189036787004822815830139354277289059199622221735465468559788012148242363525202935009554970748506470380010529081415356212168330153819866472038140604730224713844285067146986350218739224397694028156694918421391328721166735419262866501384695311160650557160448270944459047408922397521427187975079740172729900633250662638522239182456011817068380283974530056098908356125235251436029238888231353943224130223443314120635289536516554222895051730187288072751348647609017942928418700214888352013647642033991966789578693425990234707226472289286410369727296157639886580412947283437277739737700087621779861258146839641620619216236493313577791613288713883666239297075930172524676440887997923717308818636410146056845990052617023085500357847461823021309076512685169806450587716512133945360876186056797053596620547324691204967822276506522320030026531144952711671381892052181509223922479098232729077672249125062393632070251147141214173507368514187263140429618807467032320465016689862824008314138359844555724883208480929193555452099596643477659984294478451551532417752176993897447131145425790659875708169793064361957523209544321811209734292166536850129818461812246673109739849799917897953334282950852873765310672358212320551068875447113073099164344042829094915001651622826814171734354883271307349746731491383914960866444679095640432098666155890201270179370727964592955000545770988003240031935817291757695910975454563845397138904258331894655566296793094251021441844305091234969125080272652713676680484026586285656656451676915595220593985102725555789894385088047484683475723424054813909024320837594511873158935736206590330509203463866453088895542517264020547478415147490422110693138114075185547219604524094299489260588310494283397343903140798282463837149687521349042527956373941668437850008)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [33207976850400554950738,27747164064665387049043,34831578539479455080532,27452034081501942358101,247857392611126455057883222,461828407164722774384025687,295004613916182279050862680,1252381354947018170972344899533612024373337,10385831759876785952599403114963035,84046380679798444078120907456591979992800030400604,81121816146050486520846666633397734690081073832029,10304702158946406058651975116922974,88066000766185687552480081385053857012530772910175,8337320540799701992137297491442565876424989214456290680928,680645826567266807663659115866879775744097,991022561887881589846446813238782393622627,8337320540799835796608488675181415090734625104625326563428,2268149173217337386396398952549,3763492480381300689674701807719,303466651949645713753874564,276870726730069027991953643,122303742949633672072599960972804923632,290169057346870850738757880,2060145019782139935793348878585,26860891581219151323489,28558900523671824005096063351300493,33060384707474399076778,15701031452945271909210120813366861818988765627,3109852884902137712962876285372,6302364036728338949193621246414565753821506553767890166216,29856974723800044570495394712691145,550807091173959906967920705898425125297075702697075146,180784176036588914836150370941794525644,577178715886418113692707796806582042567117,276871759909884330202276302,1372178030014690700431265479841058195186132,34978125583383227965912,304684285605361614123311580,2297896001934756937470709080541,3464767863698267021890937142517402489055790443511001166051682743656929,220049884069593105600750050,1916629816033358387354751075850446999298533,3464761280073025998326171810791476255538032340318698918242473902776811,3525793483662492838916586086893,336095397918854265183117807,20447016290455841378974566117941745,295005647204103772118819314,295005056854223827994550772,2971186666981141018193452114421,10680982341436899353512551962906362900934422960188649730720837519295048277424309290589242090496508,957924454301149149377115004030711243581429842092925437,14452334449744795146183767800493422736954702088085868811015387739941349239832304947961659552342527]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 53042612820106589889129114701111709657517283115250354556345470691443961391776249895066127340088061261027336302029473284151366497123175172999926156357895116501722438032388225584254285583548311308551574174764979834970112823393104126260809532884540909780658044092772719550394901295692296546968887614089652252702226911259185935463907007079536239784401033489236409024173423801179247543721523998437928419559953522564717771482138171789948485930272591165172694947237213782303803672645807031846454514193130053528349565499773011335706684195960434927350165096735005774549586205532040332916764755876346769788642625096618384538239228001845627948881555582007869310187963034292876371846478153494923514683619978151171780740113404210520299213284194800165776225691978328372273408963191365847010283699162174267474019488967484261354324989032897914566578109380598334658156950671762316097586910873530063716833829880357624174117044372965422966507265650317588002529619741138136929134982522173399759503347224624895855830674988777644861454834917555068278947901235001494739573442736213490092298894188883214705211240153977990862909628179752449998108368388827156039138413311507003121017704898365049811801177336684430622871913625795493882477226765492444245676300890374743995331830083495162045203225805243955201903364613537924355232222090443269342445094349024890817557839136081158263934892413794688182144170282914418919061168459777703496070670275438812632407339968899060002299583242454336131359883948884603268045424931363822338322983037704230640320230069733929472222943371417896436545962215307342888888980693683308348914858989393543870525767256286850978722373119651592442409689170080407407083448567496000626462133875502722573739836983112535519224053162029169655476804104185619990577050484251868856662094005307693390300182532242834520228986139495690471295649609126766653725348806619799420308715500538269513431101366731647474399055544207948609179372534496362211628796408505481922407970457713596776462510010491381466786052243659228465304030951056924098591914948094504105003207656987087550772822100635011780917168113068812525133650220080522289956090527844047343844390371524121938985990832866210712726042582068406958491932680079752780925364318982972834850044440161294397766690702033039215551120155936635907447964465183174290538973108535660406716078781324119824872367328691318692042336584850432855949662089158843385706591615778247602795770407704314236504500459129527326427779203544238656541509611338009163328082879957112631575505973401064539171686904768675963502068630006902889786579411148215529913197074146389788114174767698840373579240534279554338119402086375882241408246352710189107208448442788911386041599592856866257193334869598508325436489461299045878943330694764337867721059030987137609178032853490594463254431942713766542579448682484059215395726132872824896001410711313225367339554941789059147413468026718441346778186558008000956246778511962441094908440101543897006967749211303468522142204119000529381466442668728822394695963207771512224934770070753854562037825465)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [70455412472758985807693058785398694459,1219692974476195613832425644657871460049469,81853548197512646098876070337838983211500058878532,2521057822779411042593951416334813894125250345552741872133176826962551,224887063087577519332565680,77467705033883779764953499147470566240156832637637,3367348036162021218834153349830,212686865177129278267371431905741808344,51628966323574197366948531989602352461758931546510541508748060,2297893584083135722607916262174,33797804220431612355359,168830130712436581604710007533045850915,1361291651836667374627295466815746541364005,1633514883671914174444245865879502182064939,275656339322847180016231212,673538885160850949533191503506502749783932123693753135,1742405908783489147590041849003479107806005,84776640686049602605867819184133198335168940385078,84776640686049602605867815557355739491281416266551,162181069660441220266041654547444441915,273244834823031467629716342,2371654503773125439661551928761940512014501306408898282644864683620681729010738047,3464771154706204543100072400615348809214182622977615600192538803086296,3464771154706204555073059456648380623235797392226204439749190250046441,1904778086091876076069653299479573256838471257238496147334012691852384389154382847]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 796250361743875299876766631594441838343046120626040404800916566977673253255586616646577747249981252163997948127335959578478781523644147586840169277273735208055066200335663056619739160675029557433021993388007788314732947916495153977124584526237293850307807322037705483590141021227118538008897919433495644459649938126796605674553773234819698108540617104544825773090651001565574897169120519731060050467382848625200607551393354201583723546225164667712563949586183754032042057688864309953320942915109421588771868034877933208468316778119430644926812505865214552117542862572740616411908538691738356565717078081603971904997494109500737164967929163958338368118279390260033331117200286790443787855305120668903414399382899029586559194714097799886464238016969095702690556592448916433614949723734936025465041128516182803568261941618896400981376171326051609011347177504426256191265532677722386955782687222078961962902528964475858514835221487103068398090583134507843113460852696557739555986948160850662798039863830869222695694025066105500833054682398509650611774489085442672907795312842874290233599491006013762270533696873579086485262952833109635211739351356321481897456097655167053741437242990941751899538430428055510824116797130912860055689624432239626729644326399166073608650672866154738318866505987512511130663185582376765776745916387172256808990621275344325466438795215038977570214080077911093356756217719152330990167662340583559156115660231012573572562998982066846375023782141954733726775621229404586918493324377967460453269527276750489529699001160395176002942945788053804033840556122951052267653002715205580155890652590402754930926474227011920476848052427218409014687515973800983618061691805318554280380854313163165662019049109345644801166502360733304694202706805411951991031020229236307443600843737359602946856271739608192292332697489767470244097582939894268241823143761925058197443198219533203732535800413613215151565607085059861726868892132921889575812727153622820048918399317319332073796651553982580879548676817272077337268386630939144640131852589950041877929982009409403157595620164894836453695166921474200763111980118499004194220350473194668538859976342705814221815215678475358401279098309075937587791107049400754017473996971629293395931697544955438779339695402455225912280109689606294704321147132255982469908193215316999262630160679382636299171401568067357002534903666813922289366549924497323508180436188156371589623725146342798224148574073506352753130132085305111336037754265918952442568350678830175874314403725372735559608324024614770680189836769533436334025727773364866584840972371388843958849824795717113701989741158682666940432162995919252487184055826013851298237720996702135420217701844868748530412507030000828400305463701800607363839038191345525802077199527554936958704268657656272432896824867254702377836196198156777246238564258023420510340509)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [51629113476070829378069515332209570802872982812275119462720650,275661947511468912363218064,220050179217498284953642129,422944491019293103486847021498777907122832960073848252915776398616,1822459324789465032247671530783,422944491019305076474482873905753724939282137337776666966378849651,721417677327847797861172697494777854792532850164671862,422944491803960752329937491520286289719464857036316629623471252918,401550522274417105615709079349811069689883216762765503772170692029,17201285935727401608761533094864319,127827129249656317311641669985838519873975738187876872971827224517401789919722793446843903]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 17334745226764146567694696168318828042101445577598946937006274422270137690585580369004932326787200228221529655789493217593399431369744429437001282236580653242317388274580363856194644615914439100716447897136954274530557049034681854745112825897596524577952795224028699795564132664560082198226687152807822406106164471888705520990421374115676348043690102331499288027551162121970140330307008776809330492275111218082956409767695367520127753413191367495887655575735114906223640437150532839117622792473569557653431118648618796564796327979879237567567875118180011633289797724943100462339278010197988415242461254064417802805351796786586178376547109826238372179372064635178172250009181980277316019966268821134570122251854165926843913202638273489523836730338023575334842487530254448840664367265537096891318653610010560585992838400337341674610516661523448532653268801073789713297399140795120501612850323980668208485523295838321307747342785680992445897378049185693397129942386329137462349856386052970530450331334122733395837157880540749417798214891905933824166954562636395345769721884114530069995213201286685837569766758986710165930675147315768774003680309268991535450948334047497617007382551632604818837194683773783037194828780792749340067078402575643607473675049808276649517197913950208335780905734735364304750866023990947892259022083167646791089133179869344136019646422971062086968687941679688932490682826268786332267507821086830681233756275800702633328170468603049009854204959285512836120480510789200769470886894840215914618729260732346547572071812046169889077390033673820830352913863806108790722304344100730885649799598527033906530502349991227714598524187928160096392147920242329081573576634452575150658555988766298137292765280807376638535969714609684198937894400949155609655505779113344801766760645088339753781707111538799456774411693568681003399347391686273792781730698770630418753140769320419425174083147006734637871001413481665718038549069716634789839806898325387351282552537964126664487248900409690957392342652280186071913548164063593348766923650576419786769435772391304216925911414866068310353921751770991569223943356158084559883330564531364687120235515834886048355569296162395794391601342429953518315872715249064302873296145826406215774999455887771476241768571902757181918135051700401468294866416578434112912916506094762492172115618630173100107378269293007121715484581312774946065519502197536569887247032618401382562757612768665081670386877077978597879685035717981752283684217129707158313037665275183903626111290475485739320928366832791416695284225175805427194142282673244874563907128868827948984688324670086868689728924677371801462671116626576225159617398062171412929721250084559797058951845435393015437733974548377832162600574531819040910861465446426858024426940479019533098758734674885217573070833448)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [6302364036728338949184316407025411688025336480764441568809,88065019370044134171826106430967376285507264489005,1633476332651908212040352438488915151595054,270826244305052601908143673,1938410545323262848902126572510722506499644,167502525002367305317672434099403531845,1546391966025558247244066780049641835210406,4462989219686478221952710071523117272576539207989865948840,2080014525801965701908995551081076813113011,270826244233001599571371743,14767386928129609512648730911975254,3464761280071922571604828481618109470145311010330138648443549081577312,2287990063768834666013166675896,84045845265893754491009408888619618890186986661817,422944492196279610791605039260023128630300912565910925005508487158,1306805262841835104560199614054408096491514,618783639005188399965749164585257640761736256074713417855092140031]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 2444334970317784867133937604822628232414559006622587038301017383041189400819837505313938799676936518783870908348706298852178785232099561060066378767419700175338736734006830596775224616783482462165677776846981221500531611280733084404531714524588726316840175650300612009989213005088846327652055547596616711638598747112997016943557024037279904165525742121432500691004578194405228928974596520816911056828175788873643449745049764778952852557981047336894776215485838346414424011960900324932203898242960832086729879962871494719272613073833435381134665898391789157017975371426470904143906635902802308112750857522320094971238657147786944411075478969266196992367808019268478247079178053949154815769772653915421607815564894499760675313601683092993969916502529227670549624566165615472650379097650339417648655378153715668555811895910879803386402900658083845761627909097372777074740421487610028904059621722811848506295872757488983042559940809187482272922510080943051331921440821803774529898776815094260040555608575402815187733616785964135863910070589087666258804643062825105263754506885046582654713964612465004158308735077401663759329404154112811721258988450761381471259303608049804437069313434438228525834186163374279779406040833655477749283710967485821406895116633749879774179867077862663387106353999900237523451135652207596189141195558418044430663514876367041298663338668369149402396014346661758528125354749636678270853759996961635113686833150661236537666183930920846178723167253547826341384753029105779583224888670208499995095634634875293187013686312174810491598141631203651723965853761374615934942365648491952338438267445999824577117110450268965868202503335183687972613706626051973242871842890494109216045880659522022308821308699854428145915269961323543054937802230574078339996337422214439259532797088310418526762494326848570680158359187572033935305725028390235453420265090103456596973598032850214597240013495295854046307871269667316684227790802210602249117732611950205055038331823878169326103059841737081331106904620564741878102247934957781110111407905610013086752504502156761131736907417876466022188822861340093063922888911538297699198398913833081784656190860677370381708181176358675035779684449371772626251536639969355164845322534277050230848952968942181717193881147855875027524679784779914863219613006489040939080749271353918876473726198767387259607800128040933380028613083889793429472598775149257457929750654609607240237375335970942531677955785339226461364372601325579608857435767697946541877641805318556161091438220643497564110267165402551955193725718489733903586848991633898264833298919876195374264046616958307640685439494700382730031933610274531841494273543311302674377312200335291433843179320056804445276044042706900573126329483193924850371568413281997588442342073313133283820050320926251558802155985030763377666217396684519188381610423249247433205090088)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [473909547334149812540024963,23041778061239888141703923252996229,769331547452189813132851123904468608893771060138125635,291384920277302867188099399,261154690966963866065611080,10527198669876401210982306745736865452857796938,379619974628471217819822413,85080734143383199721626390246577940822,3109856503562993133414639053149,83086648750900355681845256570205645151,31584104822205691111776,272040779556425413203634531,18256298122621367925345027650791784,257527913670269359289575785,1284127959085864535948227415447436523768090393555315055,379621450331966111025310067,10705599161022448156507879813536130634743720328,3109858921119466405711731141001,8207665252297519271024772466834670917963360650,83086567542028948170751430060726692239,6302364036728338949184316407025406844057772533450485442960,169491742507619843845198029228286028177,18580489856482054854326283994016147,15335353838710646004561783750535572,14767386932968116696206451462777237,304677644146914148392282518,30107896884559181425047,37192960029470448069016,290170534095339424681732505,23024130987472599820698,1285027191521580223090837809784480802941339,19229596289651804996233695677786524,14767386928132118269842755411126685,14767268085888346873336365095201182,19554045512622222052027594062571935,14767347326137463002673636210780576,14767347326141004777535788444690849,20527670504286102199176678465743266,15173045030979020879051674678077859,14767327514263787489277335301400996,168162108853705476731651227652162070949,1285030515078456469102121309226169311570344,31885750483927242927309277915916714,31561231930268816200526121895340459,32859306144902523107658745977645484,33183824698560949834441901998221741,37192905966481294404016,1279586662227377444154514932587886640769460,1246919554759578440048530158893109635066293,1116250461085670991224287503940012278688182,271841891930635480741146340827052288440,1246915566588743915661747931337405169543609,1246915566832132830905567976424772184975802,1312285006553077393785283833179656351525308,19797741476888418943878138688874941,1306838495002627783660961901197088123169214,167502525002367304874716382547309668799,5811896626924136228993497457460907401552240594792350132672,1018247145570447027908331914697823244134849,990982679043592701104819757835181323594179,31561231930274276959273072199510468,32129139399177114099020344072120773,31561231930274867327149821036112326,31885750483933294053932977056688583,153831165497308511798619345232401705812638208436680,990982679368150873680206895245650814970313,8118130109383891848239858251294583368525982154,990982679368269732852039161718379963525579,544798489266542774204427987937144079447476621220653517,8118130109383892046333237079421499264020949454,33102695060152246903597596294293967,64482852036077279565068512135916743175090279098735030549752273,212696925836676558186980704946484160979,27342490732709268752345093627849172,256319134397599661195831767,8118130094761248149007131417519029558179932632,1328608593064961958974418866115246531848665,29776379885153520329842462922942938,10348547684380452487177243057328769740576270812,270826244899466171747707358,270826244899602522196093407,712440403520580845622685921411182312211545875678013920,18661936430518818211597949595331044,18661936430518818319684340652222949,379611415068972046080715238,3486190280671449630952771201511,2258268626773776076794390751720,1862087913304042560185091041769,22068380863841420268078161786579434,83085918475215906520521124225817160171,658861771935435996669724044141352255826417,14929656102436279525083733486217716,1285027191521580223088032895861364743383541,120974433754874815665879170568156916214,2278068411928566641021048105465,298637147551892069748484604,270826244305052593585826301,19797810810001512494798210958207487]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 47638346475029827342199055094184493214278125421631800024318181926831772006114203983821005940563650440781012306105830288679820624052388137567723769847964722537268370377359044233654921233664918859515643084109528352542849585770492482381798463949961279803739868249737044886892880945815620864371383772055765124641589248630445411847294318101650609987813266256189092563974462996066968893324611780952004475726960143369577112711288875558257455832986454411741499281291670818222922806662151713785443626931843771242449190971791376404134745289809552673501686398191080354201242061907884222562624992672940313692707469897935043065709519696009559657726464624742554844460090881417895048850390135967627465848342082404698301177399120249939697275714123117247700433147472773377181940396140116946425945606714619689252888921129725366468921591457842581076113917101007251605684937750322879506248361361589766430663823033020281446648770765277240035267709618906622367103297444965395759329000737349497350718729396007126162132920532285509233240578402082137366363564383810383951751349035288998048279056796994154532644318268364916716680937970379299328807640433531628590338441122079981068595982209440807848103418122546335155386940130663797985952016261268962196490643428299123799964010429797120688406758523942079472006771873281779651010385068756390687175917958815962395999466730439703391018738138009909639808105251166396046709351809091159424545276081685331237283425905049662850374072709371363694200777646567053271344711752225771574313083637886738621230063301097750563169139106841771120327960705198067005087052396543692481123429667320126283634788326267877744867987898814048434189912218364918054202548127959128168028490790455719477700141674989056436396654885932137994365305448738084329903490278560581396643244313887205902177342285548586719078433468875323345875601403253053970014683978366804719176305567182446925961070810457914161409517195558559627597697401799943707634282438675847096323423698795027832907838563938423382654418089056378276538825056308536210141174831146599360236054304375046320545249177977956670951418241811636147029698483977166675353888108726788778660392697823318832900193271884709148445819452359165806678834629525139230843689399319496685557215510106382304947307737692131523960215118295967687424625024466188985289934673937500823160150113001209786724740057557459093981886260377971788529611140986989016184951034845919580431677212245985430818712434161753470125702022751843716651630067276710146110816910234929361236148397981561052712214264197424464686286192356194015628790785859448205717166778318854797097431440304822366653485358606586887082373536324799806599384133077683083473310836686196809359958965333651603268757015038914449888608181420362869637391626818008792394886743620907506017103421878191604359315895028042635729319326991117285485135298415772641422099332189245411733955276080951789834940191328456679511540513980840670645985115986902406464704999121093068869513211825055796222765425860906445746705676287158803064928021280811144591038942880222735778033123993593950937847125561812698295676143764357345483158504232744685243873179929979276880849867438123046297625367650252203568422103047658143001079351011042042103045903760717490942479521867703269190670155130193069837)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1344942146433688958298882933911973724465668,14767386932968117146689561650047494,2317687329479273078693224557066,304682366927719370751420940,2525695108216388159634749991471,769331547452189813132607705239969955486391365918435895,3464761280273206722798289655123476613455986797147956883920010634766909,51629088956142175836063673517464549024078494925280614491794158,272037975092747905303882481,1938474340558704874062212580944608443411189,15879459185294083261562702769874759899877092087,30831520825069258791831487177468671,32174923050122514115331,162181069660441220266041654547444443909,8118130109384703392234985750887577237122591495,17526121473371511968435389931465481,2693845784153945568554172951308,64482852015118614443003783247610838338544931186796917779507993,275667556979220712499292954,1159803280900402294818411637006050524965659,3828611932872360611611966413872859065057349391153941578696084555180829,264786191116534402437983009,20852822935228600858145583267621666,459410703171459715525684005,18905473876804768999621146206579494,152211859711862602544536231699019508522,12667977631526557293215257875106992236052228909,9278101017173960950597389185588695659926301489,26861594224124881775411,8118130113372874216858269185153720647564438325,8118130109384784521873399324335388130445699898,85080734083962077393206224299293125437,152878583060531079458132248278544984901,1260184910118091694441276199176831056424439026592557895,16958124870363124071047277217360718,37192905966452840246095,20852664488574978886387429577370448,310731128745075759459642193,232139881090439204602030930,1295952120962572553406128546040588313340755,14767347318880366147994122343295828,20690424957130144271066034308164437,20852842776119152373439598545382230,20852842742269229424229981653609303,18905493683845397565705544592567128,19392271514333923099595816681909081,14767347326141004777639144685611866,18256238699078088110348698071640923,299847992139194518105271132,14767347318883908085089217403464541,1225137494375419201804398870619161555151710,1279587991049655668828954837928911348050783,10884048715311810342165015088109796265945770848,1246916896141258254236047562030977711385441,1263255766827695813455123735332400299158370,10170087241720206099468037551102592767086209891,18905325324000054753988158311672676,10973229919367247723303718027262960903800007525,10348547684379884421227835494586370784255945574,10348536794679528953308173507605873325057125223,66503721861525336963361627398622086248290861591400,1246936169947256556636614824138824983817067,10883923461493153650492094983903998238919535470,295011108070923909943044975,224887063087577519332567920,66506398326669417275332429376212851135994928704374,51629088956142175523847788244797115317667787691642283434617719,685510409421781649528726657363536333875985056362048386,3723878398829110705295391992707,322081425018487866888758837160563309198298981323375196096716463660406944639881,28383378339406560564518708401714626224556508111031068926526339367830465505,3464761275652842964858748346826394680817702309343952954599504069176298,14767386924503865575999276838595563,34979134512859288054764,18256288239655006581368133509491694,11374371070489354574583130722593748625215237103,991019238331064732312951604331076349504496,30911659965154702896478035964242929,23041728536384761556603573106813939,430395450176852902573911030,168162514511834924725667265195124468729,4512211692724268874873293495779848147826393066937683586043,8578333428346111179672408276302737532475901823197109091006799747047693102790716950634727111306239]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 14942294191227487121995473008352602881629908769735575214510848775650773810675116666744769954647914322583506273668667761478567251722221312491555532766169668559494233207754767419242031617429478976991619629028108352715498548679886033667613574956686684121240205308881792444038844640025249850218053010657459387177858735383103069983175906092627091510163250822904912760407960347159447732682093776530366663377944490565708971284500624458267469077498694615723772889634386396705900917755732514185157396798672470407579571160029710448774559913116138797651233537870527720765925602286458125328281829506136781258602637662628958382934192662567498484947853745329491903842590463655808487815939151785372981797880794091571183157493618655150595751797911894354614598478441350066564377894582616951377378665873749110076458123759474244167066575050946189699783928758807970222107636982836405908574243267372429047654443443571778551115906037266412775947813737670790231823680775095251874050164765584205897914066741880105540871358152716761326950739426706890439108055276561226029287264331734968104728807593424342239641027898162375293825722164642222148099971654502867288916253721141203324580328821092227700142574515102896973855287963129884107688903590502299618214323462083161064347283803906055811537588121265677026319563217982874808514466946505285029106453068183745047313282928240939268107611240297964960869258906456380049687564716016883948328964703137895890247621403400634025547884728962764213863561160131073559606178112064453370684343350928523132339787524319261750048244076094269514552369754411791363156257343750741851576014148295650695401975490185374412048101080018806464039717173712106983808155088620413254608179372982446791856618844057099850340810540736342136020409743959365124568468866216757801068249594606860023822219331764696844949842350128647398339529731507104428383928364958776010006640451695765232723134500209185896920221789069052042315860725952448978826389420714417139375388054994603833836001131902335874542474209881519165026278702283998937284221508620396817103060645792181055941193755951470920411262919678004038019243577635670441984958062145214855120506345639320749366575657581223938492553047044471028223668552378298305881780313997450527224432180124579400889716447733417974500701077404144161487951428025055358699583008289675479958638477840170536737916326757986611897234285184220066260030999225794937029702756166357910647010876942933936880645433207628624343165267531170662022563234461590037444266633254308081180129668852441787827404131358013078953460702236575129944477427967151606203946410000543880203104703687716821061466695458991924370816554938954006875582719692123687883845386172723709200464951738174035598166436892000897110405204899311492348771981606080240055720445530429090277267737905022073154972200796298579352725685432254341833952354846786549632430045022814062656851922731914686694100656157205173538338088688694426604776831809189967811726199074969426221761790579550662424963750176324160364716455253892506168027779455806195636369711250184874683846296802556887435611844026026212852268021281921752051065580302494701374000769313174018950565025703678342185481592117575898644901794310852548221296825509811702549552149715189)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1159804610209557422664466851597824001092644,124297584992829850032735703365343128613,6302364036728338949194285616993820317736868097041688865832,51628966254731624242113678936450579727220320433662351851301931,28383324403058180788106773262399168196256656872405118798914079954421328940,51628966284663177774650570701261747897707931865003403221314605,6302364036728338949194285616993793713104659201380947242031,3464761275251647907190893132605652007184729485385938111053580756495408,2104869530170618541327562473248121748550778136388133603728531933992726235642997810,3464761273644170394568867825486945138908795124322342070746501167885363,3464761277059453233923578464356663024122446953570662614214833024707636,1904772656570670711557201704494854679273999189214313512663789917976641566510328886,422944491019308069629836111259380155144385315084903790413488237624,28383324393185153370619751047639046281581267646928813404646072407632555087,256319134397599661195832419,28383378339413791932849418768983373155901073382385346097288996811420118209,51628966188878552671805032292283893113168339485640042344263165,991022560021454200735255627365207980125695]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 111682888364667137963561932176164837824823235020726383057308312673895851326266789489256467314728643254493663409228913885281277291773091468523512582383578699390501819492985392990808065843296523295517657261937513717030930565863150955950518474886308142511177692231954596034205125204020284497077321859035784926708372410716582872828943473159052027207624559345440873567763141099769620724934817176299571763445400945695710599774676374232183087332037729683345763625504723705356221623357805422817374682079950909419698562347564386686310242797405442591749610569604732318091151501194768745786026246198094146155624790462544103515976005906815703185448471731537098356746667646890019856570660271283934836823267820363246775053847794361408510258845425429319129343309161436062699522883499456843687350929739450747551962725941371725212479896195997852943294430544425877312088252926808218703759511551314816634281256523767729263026529964820964759222181563462064447631175088430447614227576455456672406599068828672307809919609220905306053857971265377149027886009575072702440804721925230381556425290405509050619856352526284917335369596200120003797599704553568566451475464151036934979845121106231764718217909620418870480638476676964774976723545859541509265171316017168552830906290676800055740400824003984950419491980978741513062220100665355018275931317078467119455984109460771299131660950670547161057585446772674559013004349878705113817898255758572418425800472937877191821330970136658692750751268680890130148959069494191532953761866064587367323651245198341802919934217256740448358631102900106006019243349317625253544319546166902299177171758109704687205887884944832123062052918654390663987088074750904060357682600095010802696023843492267130294375958116507680417767090631704858607614354905083336049341846651700155681788805614047927055858369398272848636802237040381605771553806936874884244956926283816172314706254362317201919707134007022482752074310176995160582102022694969173970936429787941121489048852794141715093072314146332012797347609982970916982144643906239219536493882878240718803416269479669158345529432123128214181228160504846093633714271234913111737940672522272129423011388278841191427012249362377345701540441999589187934066068623014150203023454151499099446894444629408978345312433777150609683164473580062112151271919237364108615800463144209068828821225109355639964628045680306078949832550399368050358479672105352835623963498874117968953307020675621866998173524215892245186777932535622613197089242101143100600386652387152389420516163990139759142547433699102781833006237590176358492212004171963640339524262565302566812169076420591699492946262016964931297936170386333556564794369368758209186429668558593384926134778221998584490906589424094078519448431569028387198166358051677920312998886158640130677309331382355301665637415459483231255662018235089382521138096125503388259839695826997035266986574983536826166636)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [769331547452189813132607705239969955486391366723743286,769331547452189813132607705239969955522457549017099894,6302364043670917746869215259664235738360584681946893692536,422944491828507623035859019495583272239676564640257822822960639610,8118456826320911986129636128487632914466877051,2486009694874040979285677485692,2446448806352971854172592582269,2446429463539858020105797283454,15497613115538974014432963699977855,20852545584667726548189929472306816,19392271514333923189687600438619777,18256377393098203725018368021671554,18256377388262500446559851322846851,1361292982038288152414793133192667157278341,6302364036728338949182322321385322698257120753292390870665,769331547452189813132607705239969955486391366723743371,3464761270430049103762058279895140250637451709232813340649409555115665,4314014411235121660250208993303011584308494449009609534020189307186835,6302364036728338949194285616993793713104659201380947242644,51628966188880379593485853425217304094773598032825169728155285,1246918889983311359986183553878619909303962,3464761270430049103769001126454218020490261387410172635446587901783913,28383324381666621346768667942845108382284887673591041735109279584130871201,15603897595387830760841745178600712291808485779397804636371411307410123182175628996562,168162514511834927087427090529700851671,3464761281076258849266697849846739748633259743241168516301973558833124,138853896363486881324445138572161771163568609079276,15603897613480344704172400713533717611532804982804919651997675147407560017739506429951]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 52791456973366319794063574557939111915111615845562871489627206442075299310365835677288828892773090834816660997118408135944143008313420969076461142452509377622972456998216856862154463169932030390351288896951641895254783551376561516460326306096694577268830385440522880472352510542863708172193837079279204175129419436771916343115950935385876121315577338607882192031896712529558480490117792985606036706749584121894136392125671871061574484787465193481043180575344321592228064420652713206842476971504000469964328598218865755585534831307678122883448579530890013350187824178063682264487941849239979604038433379881482995582460243383286125297363501501058485555000807714254708496629429037551040893149853635678335727576031398259902905087312707759747558292818903684839408875580383030359265875419607501085488921687513210077673961349170158161431887551081313845134831402590045910255361793296742319649154223634546128466155614677274880498613614252304592994029004511363128721282221377808478475783148469483717102178241244901983027219726027329561937596653251081049721462899491218495142337982258064602796453933292862586544838458884542151249124329478501723106800563041741173926223232563828894528131826287779634913318094669107834074124300372283717814266434659896773808069649394203803090376537046349880355282105181516275762007021751346542961466982471267026244519615429689892383226093966967097558996060257138606455891972238849001690631038843099363210187180764278181851679714735619568424268445235939490114209405301469999338171932195151523585949017186089762505021325215808889923899312755784340742266930250538021544560998207659299480036395507006875400798415735525724057529927492891708539142060890675070609273169987115268240265363755213083894183034203403918089873203318895016374497312555151799447821885732617095554122952417906967288804577700532596378554813662417109953611850632063207708046871266666667824187908384739662726128435443324582758541332523898899972752743482463708270187733267322158085038982309194083669314408525292424071288927354292831436845861099695339393230298778513116649670546593352972774736573660349064303112076301949064666788817823716687418616085135984244982324064453551093813833100568329595949502410694652344042318035779183679079132009324320271233089139850186788357260246094296047282859136203755786357668804511318446777860210184472805445365621790269875270013768857427871924731915506059477606450454828955856101060294662202826580270260047033375400514717348462955193246544055055371872926546073589838324045464241284025398277425497526504189665062660947501909838438736259383467063267657784501761916262517557227370863367210753752718415623329122768211377575541503251116636537325500214347076730762367667484695752446877411923579045265566182972817185276095150234886386608490448701257544288538757293179982166019947524753969840415541312757481307215466270229343380845124506503963339873985508102872314178549732011454438031676033381250477444435624)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [93912542413597389298414026518551019956834883514771]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 404 s16 12288 (Replay.Compact.unpack 404 12288 145593273441729523151496891440543053133873703057926067322027299367354098011485884492917141402887293980100880869637184903067681809676226903453920672048022369085085421081781979425663397900001480682428846589911246869528156066306002050113776819137956607517139407185582144866758697237581094489098723658633516199352439255396975023628815167239940160448192871101824918306277417612183010818416871044819077075182033288108728988594407817920918408838212422771702247524947927508133049855205424759901509486571147104806737852857206857602203981542135742737863030756711793489830426813148379062939036399785775992921880872819084506358012262356082134081238837329640759898600498567077601472856569366961123213094098078875609856967005347821262897145147958656823121045842286366396649201381226113360297248699484255728795648701540970743571738263021501120641266619403777391385652353690140402786154331339382379207262257885143773860533794031808274308070298653086451371924689799899545875823356887264598725817043458175210018840967476820260487071055505492003623210533729038718937793545581000261266401509039492072564967806406474529502252321254782231968475465259028448296772456206653526009797875558108782764469372761597666917117487300094409842126662195517950377218945095318597272599656280094473054405306056647801696890749058907041039153701717153538082197482302613893628728706666693435156630473008051036200022888526380717013003723706445720484852242085174748174200198125595801336500417723954344885930701034414395558391181854368128164657056221641522897022769539402685268855912877855416825652489585553942322662701543150114591479933241703840797429183130262222200884154284980179998430266274934125974210983200808336807128314475800837942130225778956666636542695039701970286628959515918108254462581650681194890147763815365679861986424987093799422595238145115065015632081146874915986915139126306157984689603190283210721413329574339591507021418126902060687435709171203051061287456967795263166953113652127781393529289800847151541872671451569478078939399645667748444020623743222074773333292248848260639296634445760210950668534524640096803979873319826894301126495751176791717579072447597443915386233161343627714652401688114210153697082609741686850799996016370163611145652979709547996313553576)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 232036491323215657241801590886300640777455232281679621224981575950929967972352 := by
  have h := step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))) 12691
  rw [show get s17 12691 = 232036491323215657241801590886300640777455232281679621224981575950929967972352 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1.H4 := by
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
  have bit5 : assign z 20 = false := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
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
  have bit8 : assign z 124 = false := by
    have eq : assign z 124 = true ↔ Seen z 59 1 := cell (x:=59) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 60 = true := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 28 = true := by
    have eq : assign z 28 = true ↔ Seen z 27 0 := cell (x:=27) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 76 = true := by
    have eq : assign z 76 = true ↔ Seen z 11 1 := cell (x:=11) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (232036491323215657241801590886300640777455232281679621224981575950929967972352 : Nat).testBit i → i=29 ∨ i=40 ∨ i=57 ∨ i=65 ∨ i=121 ∨ i=153 ∨ i=156 ∨ i=181 ∨ i=182 ∨ i=192 ∨ i=248 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (232036491323215657241801590886300640777455232281679621224981575950929967972352 : Nat) < 2^k := lt_of_lt_of_le (show (232036491323215657241801590886300640777455232281679621224981575950929967972352 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (232036491323215657241801590886300640777455232281679621224981575950929967972352 : Nat).testBit i.val → i.val=29 ∨ i.val=40 ∨ i.val=57 ∨ i.val=65 ∨ i.val=121 ∨ i.val=153 ∨ i.val=156 ∨ i.val=181 ∨ i.val=182 ∨ i.val=192 ∨ i.val=248 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
