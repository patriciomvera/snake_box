import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 2348851203))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 10939949187))))) (.fork (.fork (.fork (.fork (leaf 58638879653990817760051331) (leaf 7147429601283)) (.fork (leaf 11545476112387) (leaf 37933755179011))) (.fork (.fork (leaf 37934023614467) (leaf 81922811273347)) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (.fork (leaf 90719172731011) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (.fork (leaf 7231862348606289805445) (leaf 1105927)) (.fork (leaf 39033266823171) (.fork (leaf 39033669476355) (leaf 39034206347267)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39035280089091) (leaf 109410601984131)) (.fork (leaf 109411004637315) (leaf 109411541508227))) (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 22541129293829) (leaf 22541666164741)))) (.fork (.fork (.fork (leaf 22541666230281) (leaf 40134926082057)) (.fork (leaf 79791760533807327459983364) (leaf 84122371432581))) (.fork (.fork (leaf 110511187370117) (leaf 110511187435657)) (.fork (leaf 6198790635083801870468) (leaf 7379454313395251101828))))) (.fork (.fork (.fork (.fork (leaf 7379454317793767399558) (leaf 1138699)) (.fork (leaf 41232558546947) (leaf 41232692764675))) (.fork (.fork (leaf 41233498071043) (leaf 41234571812867)) (.fork (leaf 111609893707907) (leaf 111610027925635)))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (leaf 15944059559941))) (.fork (.fork (leaf 24740957921293) (leaf 24740957888517)) (.fork (leaf 42334217805837) (.fork (leaf 81000834017446539126980612) (leaf 95117487743109)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7526974222789667537028) (leaf 7527046286980976582794)) (.fork (leaf 25840603766799) (leaf 81605370651179753903570950))) (.fork (.fork (leaf 81605370723237347941498886) (leaf 96217938927759)) (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)))) (.fork (.fork (.fork (leaf 7600842271574514024582) (leaf 1187857)) (.fork (leaf 18143082815497) (leaf 44531361882121))) (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (leaf 6493974569610265067656))))) (.fork (.fork (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638256168252850316)) (.fork (leaf 7674638256168252833928) (leaf 1204243))) (.fork (.fork (leaf 82814444134824463330082835) (leaf 83023128322179)) (.fork (leaf 85222151577731) (leaf 116008477155459)))) (.fork (.fork (.fork (leaf 98416425328771) (leaf 116008611373187)) (.fork (leaf 1220629) (leaf 46730922074131))) (.fork (.fork (leaf 29139004465171) (leaf 46731190509587)) (.fork (leaf 46732801122323) (.fork (leaf 15944596496389) (leaf 29139004497941)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 46731190542357) (leaf 46732801155093)) (.fork (leaf 29139004465157) (leaf 46732801187861))) (.fork (.fork (leaf 99516071190675) (leaf 117108257235091)) (.fork (leaf 117110136283283) (leaf 99516071190661)))) (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117110136283269) (leaf 6641530511650192507012))) (.fork (.fork (leaf 7822122132367603810436) (leaf 7822230220957885309074)) (.fork (leaf 7822230220957683957892) (leaf 7822230220957885309060))))) (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140563)) (.fork (leaf 47830433718291) (leaf 47830836387863))) (.fork (.fork (leaf 84023517438318590189256710) (leaf 84023517546408279781031942)) (.fork (leaf 87421443301523) (leaf 100615582834835)))) (.fork (.fork (.fork (leaf 100615985504407) (leaf 118209782161559)) (.fork (leaf 100615985488019) (leaf 118209782145171))) (.fork (.fork (leaf 118209782210711) (leaf 7895918115861830975622)) (.fork (leaf 1253401) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 88520954929301) (leaf 119307280507029))) (.fork (.fork (leaf 119307817394327) (leaf 119309428072601)) (.fork (leaf 119309428007049) (leaf 6789122479188201341064)))) (.fork (.fork (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596)) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584))) (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 32437673631771) (leaf 50029859676187))))) (.fork (.fork (.fork (.fork (leaf 32437539397651) (leaf 50031738724379)) (.fork (leaf 32437673615379) (leaf 50031738740763))) (.fork (.fork (leaf 50031738707987) (leaf 85232590957989897410068490)) (.fork (leaf 120407194820755) (leaf 8043618171440365453450)))) (.fork (.fork (.fork (leaf 51129237020685) (leaf 85835946946058649289785356)) (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076))) (.fork (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924)) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 52228882915351)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 86440483642843358226989070) (leaf 86441664234464075638292494)) (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350))) (.fork (.fork (leaf 88521357615255) (leaf 88521357582479)) (.fork (leaf 122606352326807) (leaf 7010483411371519295630)))) (.fork (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 8191210140077751713934) (leaf 1318945))) (.fork (.fork (leaf 18144022470681) (leaf 18144022470673)) (.fork (leaf 53328528793629) (leaf 18144022437905))))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 18143888220177)) (.fork (leaf 53328528777241) (leaf 53328528777233))) (.fork (.fork (leaf 53328528744465) (leaf 106113677910169)) (.fork (leaf 123705863954585) (leaf 106113677910161)))) (.fork (.fork (.fork (leaf 123708011454623) (leaf 106113677861009)) (.fork (leaf 123708011454617) (leaf 123708011454609))) (.fork (.fork (leaf 8264866511433774596240) (leaf 23641983311875)) (.fork (leaf 91820295217283) (.fork (leaf 94019318472835) (leaf 8338730055520019054755)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 24741763391523)) (.fork (leaf 29139809902627) (leaf 55528088969251))) (.fork (.fork (leaf 29140078338083) (leaf 29140078370853)) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (leaf 29140078338053))) (.fork (.fork (leaf 55528894341157) (leaf 99517413499043)) (.fork (leaf 125905692565667) (leaf 125906229436579))))) (.fork (.fork (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 125905692565637) (leaf 125906229436549))) (.fork (.fork (leaf 6641602578041397330052) (leaf 8412526040113757855906)) (.fork (leaf 8412490009117514285188) (leaf 8412526037914533249156)))) (.fork (.fork (.fork (leaf 8412526040113757855876) (leaf 1368103)) (.fork (leaf 25841275035683) (leaf 56627600613411))) (.fork (.fork (leaf 30239724216359) (leaf 56628003282983)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059360931) (leaf 127005875298467)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 127005875364007) (leaf 8486285992611741450374)) (.fork (leaf 31338833174565) (leaf 22542605918217))) (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088)))) (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 1400875) (leaf 32438747504683))) (.fork (.fork (leaf 32438613270563) (leaf 58827831877675)) (.fork (leaf 32438747488291) (leaf 58827831894059))))) (.fork (.fork (.fork (.fork (leaf 90068884478223274941366282) (leaf 96218878664867)) (.fork (leaf 129204361732267) (leaf 129204227498147))) (.fork (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042)) (.fork (leaf 1417261) (leaf 90671650296583557193433100)))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (leaf 130304007577765))) (.fork (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)) (.fork (leaf 8707709976289488486540) (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1433647) (leaf 34637770743847)) (.fork (leaf 25841409253391) (leaf 61027123585063))) (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 97318524477583)) (.fork (leaf 131403519221927) (leaf 131403519221903))) (.fork (.fork (leaf 131404458746027) (leaf 131403384938639)) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750))))) (.fork (.fork (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)) (.fork (leaf 1450033) (leaf 26941189365801))) (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 26941189333009) (leaf 62125695688745)))) (.fork (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 62125695672337) (leaf 62125695639569))) (.fork (.fork (leaf 106114751783085) (leaf 106114751783057)) (.fork (leaf 132504104607919) (.fork (leaf 106114751766673) (leaf 132504104607917)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132503030833297) (leaf 132504104607889)) (.fork (leaf 8855234388183685070992) (leaf 63225878454323))) (.fork (.fork (leaf 63225475784739) (leaf 63225475784723)) (.fork (leaf 63225878437907) (leaf 133602945179827)))) (.fork (.fork (.fork (leaf 133602810945699) (leaf 133602810945683)) (.fork (leaf 133602945163427) (leaf 133602945163411))) (.fork (.fork (leaf 1482805) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))))) (.fork (.fork (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)) (.fork (leaf 93091568025198314593222676) (leaf 101716973625493))) (.fork (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)) (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)))) (.fork (.fork (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)) (.fork (leaf 1499191) (leaf 93694038668630720082395158))) (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407757334)) (.fork (leaf 101717107957911) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630))) (.fork (.fork (leaf 1515577) (leaf 31339772813353)) (.fork (leaf 31339638497305) (leaf 66524279119913)))) (.fork (.fork (.fork (leaf 66524279119897) (leaf 66524279021593)) (.fork (leaf 106115288719541) (leaf 101717107974297))) (.fork (.fork (leaf 136901614297269) (leaf 106115288719513)) (.fork (leaf 136902151184567) (leaf 136901614297241))))) (.fork (.fork (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 136901614280857) (leaf 136902151184537))) (.fork (.fork (leaf 34638576050203) (leaf 94902964506261946789871642)) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)))) (.fork (.fork (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562)) (.fork (leaf 33539064504365) (leaf 33539064504349))) (.fork (.fork (leaf 33539064438813) (leaf 33538661785629)) (.fork (leaf 1564735) (.fork (leaf 34638576148527) (leaf 34638576148511)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 34638576082975) (leaf 96114251527134608588390430)) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 140200551833759) (leaf 140200551768223))) (.fork (.fork (leaf 1581121) (leaf 7121298999747529801888)) (.fork (leaf 9445602264933595545776) (leaf 9445602264933595545760))))) (.fork (.fork (.fork (.fork (leaf 9445602264933595480224) (leaf 9445602264933327044768)) (.fork (leaf 9445602263833815416992) (leaf 1613893))) (.fork (.fork (leaf 55531042086981) (leaf 55531042021381)) (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380)))) (.fork (.fork (.fork (leaf 117111747322053) (leaf 112713432342661)) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 125908377182341) (.fork (leaf 8412670172896167502018) (leaf 7822338331541218279556)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8412634141899923931268) (leaf 8412670172895966150788)) (.fork (leaf 70) (leaf 198))) (.fork (.fork (leaf 4899528711) (leaf 5839052807)) (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)))) (.fork (.fork (.fork (leaf 14430052551) (leaf 15503794375)) (.fork (leaf 13490512007) (leaf 15503909063))) (.fork (.fork (leaf 14430036103) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (leaf 1646665))))) (.fork (.fork (.fork (.fork (leaf 44535120453701) (leaf 48933166964805)) (.fork (leaf 40136939708425) (leaf 48933703852103))) (.fork (.fork (leaf 48933166964745) (leaf 114912455614661)) (.fork (leaf 119310502125765) (leaf 128106595147973)))) (.fork (.fork (.fork (leaf 110514274869385) (leaf 119311039013063)) (.fork (leaf 128107132035271) (leaf 128107668906183))) (.fork (.fork (leaf 119310502125705) (leaf 128106595147913)) (.fork (leaf 8560262142083443753096) (.fork (leaf 74) (leaf 202)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 817072465783336024931681452042) (leaf 14698520779)) (.fork (leaf 15772262603) (leaf 13758980235))) (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (leaf 70730204155725631133859978)))) (.fork (.fork (.fork (leaf 1679437) (leaf 44535388921925)) (.fork (leaf 44535388921869) (leaf 51132458688581))) (.fork (.fork (leaf 42336231399437) (leaf 51132458688525)) (.fork (leaf 59928551710733) (leaf 114912724082885))))) (.fork (.fork (.fork (.fork (leaf 121510062301387) (leaf 130306155323595)) (.fork (leaf 121509793849541) (leaf 130305886871749))) (.fork (.fork (leaf 130306960629963) (leaf 121509793849485)) (.fork (leaf 130305886871693) (leaf 44535523139655)))) (.fork (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (leaf 122609439695047))) (.fork (.fork (leaf 131405532717255) (leaf 1712209)) (.fork (leaf 62128917192781) (.fork (leaf 62128917192777) (leaf 62128917192721)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 101553310987325458780586000) (leaf 123709085556937)) (.fork (leaf 132506252353741) (leaf 123709085556881))) (.fork (.fork (leaf 123709085524113) (leaf 8265082710607389065360)) (.fork (leaf 8855446076609906966672) (leaf 1728595)))) (.fork (.fork (.fork (leaf 63227757764691) (leaf 63228026200147)) (.fork (leaf 63227623530515) (leaf 133605092925651))) (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605361344659) (leaf 1744981))))) (.fork (.fork (.fork (.fork (leaf 51133264076869) (leaf 51132995510293)) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)) (.fork (leaf 102762974726248130400518164) (leaf 121510330785989)))) (.fork (.fork (.fork (leaf 121510330785941) (leaf 121510599237781)) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540))) (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (.fork (leaf 9003002018649834291348) (leaf 65426780905495)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122610110881991) (leaf 119311441649815)) (.fork (leaf 122609976631495) (leaf 135804653068487))) (.fork (.fork (leaf 122609976533143) (leaf 1777753)) (.fork (leaf 53332287348821) (leaf 66526426882133)))) (.fork (.fork (.fork (leaf 48934106603545) (leaf 66526963769431)) (.fork (leaf 53332287348761) (leaf 66526426882073))) (.fork (.fork (leaf 53332287332425) (leaf 66526963769429)) (.fork (leaf 53332287332377) (leaf 66526426865737))))) (.fork (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 66526963769369) (leaf 66526426767385))) (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 119311441764505) (leaf 136904298930391)))) (.fork (.fork (.fork (leaf 123709622509721) (leaf 136903762043033)) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136904298930377)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (leaf 8265118743802991411352))) (.fork (.fork (leaf 9150593986187843240088) (leaf 9150562459341049888920)) (.fork (leaf 9150593986187843141784) (leaf 9150593986187708924056)))) (.fork (.fork (.fork (leaf 1794139) (leaf 104576584825608357357961242)) (.fork (leaf 122610379350219) (leaf 121510733373595))) (.fork (.fork (leaf 122610245066955) (leaf 122610245001371)) (.fork (leaf 9224371956933029675162) (leaf 1810525))))) (.fork (.fork (.fork (.fork (leaf 53332555816989) (leaf 51133398294557)) (.fork (leaf 53332555767837) (leaf 53332555702301))) (.fork (.fork (leaf 51132995575837) (leaf 123709890978005)) (.fork (leaf 139103322218715) (leaf 139103053766869)))) (.fork (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 139103322218701) (leaf 139103053717709))) (.fork (.fork (leaf 8265136760400524181660) (leaf 9298167940976811278492)) (.fork (leaf 1826911) (.fork (leaf 53332690034719) (leaf 105785658223678075989245982)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140202833862875) (leaf 140202833862871)) (.fork (leaf 140202833862815) (leaf 140202699612375))) (.fork (.fork (leaf 140202699612319) (leaf 140202699579551)) (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766)))) (.fork (.fork (.fork (leaf 9371950412022486253726) (leaf 1843297)) (.fork (leaf 53332555800657) (leaf 106389051217826615441096736))) (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))))) (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 123710025212113)) (.fork (leaf 123710025212065) (leaf 123710025113761))) (.fork (.fork (leaf 123709890896033) (leaf 9445746397716005191888)) (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304)))) (.fork (.fork (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072)) (.fork (leaf 63228831637603) (leaf 63229100073059))) (.fork (.fork (leaf 63228697403427) (leaf 133606166798563)) (.fork (leaf 133606435234019) (.fork (leaf 133606032564387) (leaf 133606435217571)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8634112179769926238370) (leaf 1876069)) (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756))) (.fork (.fork (leaf 107598678058756990325784612) (leaf 107598678076773038304034852)) (.fork (leaf 130307497681061) (leaf 130307766132901)))) (.fork (.fork (.fork (leaf 134706081079461) (leaf 130307497435301)) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))) (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 1892455) (leaf 61029808136231))))) (.fork (.fork (.fork (.fork (leaf 131407277777095) (leaf 135805324288199)) (.fork (leaf 128108608413863) (leaf 131407143526599))) (.fork (.fork (leaf 135805726941383) (leaf 131407143297191)) (.fork (leaf 9076870068535266394278) (leaf 1908841)))) (.fork (.fork (.fork (leaf 66528037642343) (leaf 66527500754985)) (.fork (leaf 66528037642341) (leaf 62129454227497))) (.fork (.fork (leaf 66527500738601) (leaf 57731139051561)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66527500509225) (leaf 136904835916005)) (.fork (leaf 136905372803303) (leaf 136905372803301))) (.fork (.fork (leaf 136904835899593) (leaf 136905372803273)) (.fork (leaf 9150666052579048063144) (leaf 8855486620552901755048)))) (.fork (.fork (.fork (leaf 9150634525732254580904) (leaf 9150666052579047833768)) (.fork (leaf 9150666052578913616040) (leaf 109412288176133265261609002))) (.fork (.fork (leaf 131407546245323) (leaf 130307900334283)) (.fork (leaf 9224444023324234498218) (leaf 1941613))))) (.fork (.fork (.fork (.fork (leaf 62129722712165) (leaf 62129722712109)) (.fork (leaf 59930565189677) (leaf 62129722662989))) (.fork (.fork (leaf 62129722662957) (leaf 62129722466349)) (.fork (leaf 59930162339885) (leaf 139104396091627)))) (.fork (.fork (.fork (leaf 132507057873069) (leaf 139104127639781)) (.fork (leaf 130307900350637) (leaf 139104127639725))) (.fork (.fork (leaf 139104396091621) (leaf 139104396091597)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 139104127590605)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (leaf 9298240007368016167084))) (.fork (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476)) (.fork (leaf 9298240007367613317292) (leaf 1957999)))) (.fork (.fork (.fork (leaf 62129856929839) (leaf 140203907735787)) (.fork (leaf 140203907735727) (leaf 140203773485287))) (.fork (.fork (leaf 140203773485231) (leaf 140203773452463)) (.fork (leaf 8855513644349823500462) (leaf 1974385))))) (.fork (.fork (.fork (.fork (leaf 62129856946257) (leaf 70926084186217)) (.fork (leaf 62129722695761) (leaf 70926084186193))) (.fork (.fork (leaf 70926084153393) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)))) (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 132507192107241) (leaf 132507192107185))) (.fork (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896)) (.fork (leaf 9445818464107209818288) (.fork (leaf 9445818463007429755056) (leaf 114)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 7852679267))) (.fork (.fork (leaf 7852679251) (leaf 7852679219)) (.fork (leaf 8255365235) (leaf 7986896995)))) (.fork (.fork (.fork (leaf 7986896979) (leaf 7986896947)) (.fork (leaf 8255332451) (leaf 8255332403))) (.fork (.fork (leaf 7718330451) (leaf 7718330419)) (.fork (leaf 7718199347) (leaf 16577896691))))) (.fork (.fork (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (leaf 16443662515))) (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (leaf 16577880243)))) (.fork (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (leaf 16309313747))) (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (.fork (leaf 2007157) (leaf 66528306159717)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 64329148571733) (leaf 64329148571701))) (.fork (.fork (leaf 64329148440629) (leaf 139104933028083)) (.fork (leaf 136905641320677) (leaf 136905641320661)))) (.fork (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 139104664576181))) (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 2023543))))) (.fork (.fork (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 65428660215863) (leaf 140204444672243))) (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 136905775538359) (leaf 140204310421735)))) (.fork (.fork (.fork (leaf 140204310421719) (leaf 140204310421687)) (.fork (leaf 135805995376823) (leaf 135805995245751))) (.fork (.fork (leaf 2039929) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816))) (.fork (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)) (.fork (leaf 9445854496202495295672) (leaf 2056315)))) (.fork (.fork (.fork (leaf 67627683504187) (leaf 67627683373115)) (.fork (leaf 140204713140467) (leaf 139105067229419))) (.fork (.fork (leaf 139105067229403) (leaf 140204578857195)) (.fork (leaf 140204578857179) (leaf 139105067180253))))) (.fork (.fork (.fork (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196)) (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212))) (.fork (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884)) (.fork (leaf 140204578824415) (leaf 9445881521099734106334)))) (.fork (.fork (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230)) (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766))) (.fork (.fork (leaf 70926621089889) (leaf 70926621089857)) (.fork (leaf 116061638510497148659564608) (.fork (leaf 3187075) (leaf 3195139)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3219847) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3326211))) (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3449251) (leaf 3482023)))) (.fork (.fork (.fork (leaf 3514795) (leaf 3547567)) (.fork (leaf 3227913) (leaf 3326217))) (.fork (.fork (leaf 3178765) (leaf 3211535)) (.fork (leaf 3244303) (leaf 3408145))))) (.fork (.fork (.fork (.fork (leaf 3457297) (leaf 3490065)) (.fork (leaf 3522833) (leaf 3358995))) (.fork (.fork (leaf 3162391) (leaf 3326231)) (.fork (leaf 3375385) (leaf 3408153)))) (.fork (.fork (.fork (leaf 3424537) (leaf 3473689)) (.fork (leaf 3490073) (leaf 3522841))) (.fork (.fork (leaf 3162395) (leaf 3375389)) (.fork (leaf 3391773) (.fork (leaf 3440925) (leaf 3473693)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3490077) (leaf 3522845)) (.fork (leaf 3359007) (leaf 3408159))) (.fork (.fork (leaf 3440927) (leaf 3473695)) (.fork (leaf 3490079) (leaf 3211559)))) (.fork (.fork (.fork (leaf 3309863) (leaf 3326247)) (.fork (leaf 3408169) (leaf 3424553))) (.fork (.fork (leaf 3457321) (leaf 3506473)) (.fork (leaf 3522857) (leaf 3195179))))) (.fork (.fork (.fork (.fork (leaf 3326251) (leaf 3375405)) (.fork (leaf 3391789) (leaf 3440941))) (.fork (.fork (leaf 3457325) (leaf 3506477)) (.fork (leaf 3522861) (leaf 3408175)))) (.fork (.fork (.fork (leaf 3457327) (leaf 3375413)) (.fork (leaf 3391797) (leaf 3424565))) (.fork (.fork (leaf 3473717) (leaf 3506485)) (.fork (leaf 3522869) (.fork (leaf 3359031) (leaf 3359035)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3391803) (leaf 3440955)) (.fork (leaf 3473723) (leaf 3506491))) (.fork (.fork (leaf 3244351) (leaf 3350935)) (.fork (leaf 3547567) (leaf 3178821)))) (.fork (.fork (.fork (leaf 3195205) (leaf 3227973)) (.fork (leaf 3260741) (leaf 3342661))) (.fork (.fork (leaf 3162439) (leaf 3211591)) (.fork (leaf 3227975) (leaf 3293511))))) (.fork (.fork (.fork (.fork (leaf 3342663) (leaf 3162443)) (.fork (leaf 3195211) (leaf 3244363))) (.fork (.fork (leaf 3342667) (leaf 3178833)) (.fork (leaf 3244369) (leaf 3391829)))) (.fork (.fork (.fork (leaf 3424597) (leaf 3473749)) (.fork (leaf 3490133) (leaf 3539285))) (.fork (.fork (leaf 3359067) (leaf 3440987)) (.fork (leaf 3277151) (.fork (leaf 3318163) (leaf 3408225)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3440993) (leaf 3473761)) (.fork (leaf 3490145) (leaf 3514795))) (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3457381) (leaf 3539301)))) (.fork (.fork (.fork (leaf 3457387) (leaf 3285391)) (.fork (leaf 3408241) (leaf 3441009))) (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3506545) (leaf 3539313))))) (.fork (.fork (.fork (.fork (leaf 3252619) (leaf 3408249)) (.fork (leaf 3424633) (leaf 3449251))) (.fork (.fork (leaf 3473785) (leaf 3506553)) (.fork (leaf 3539321) (leaf 3187075)))) (.fork (.fork (.fork (leaf 3219847) (leaf 3416479)) (.fork (leaf 3383707) (leaf 3178881))) (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 1138695) (.fork (leaf 1105931) (leaf 1138823)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9664782352) (leaf 10201653272)) (.fork (leaf 11543830572) (leaf 11678048302))) (.fork (.fork (leaf 12080021511) (leaf 12080701492)) (.fork (leaf 12482723847) (leaf 12483354682)))) (.fork (.fork (.fork (leaf 1105999) (leaf 14227767303)) (.fork (leaf 14228185172) (leaf 15033171975))) (.fork (.fork (leaf 15033491552) (leaf 15301640199)) (.fork (leaf 15301927012) (leaf 16643981319))))) (.fork (.fork (.fork (.fork (leaf 16644104312) (leaf 16912449543)) (.fork (leaf 16912539772) (leaf 17046683655))) (.fork (.fork (leaf 17046757502) (leaf 9663807499)) (.fork (leaf 9664815120) (leaf 10200743947)))) (.fork (.fork (.fork (leaf 10201686040) (leaf 10603446283)) (.fork (leaf 10604339230) (leaf 11543085067))) (.fork (.fork (leaf 11543863340) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12482723851) (leaf 12483387450)) (.fork (leaf 1138767) (leaf 14227767307))) (.fork (.fork (leaf 14228217940) (leaf 15033171979)) (.fork (leaf 15033524320) (leaf 15301640203)))) (.fork (.fork (.fork (leaf 15301959780) (leaf 16643981323)) (.fork (leaf 16644137080) (leaf 16912449547))) (.fork (.fork (leaf 16912572540) (leaf 17046683659)) (.fork (leaf 17046790270) (leaf 86871082516496))))) (.fork (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 9664323600) (leaf 116557896908816))) (.fork (.fork (leaf 123154966773776) (leaf 136349106503696)) (.fork (leaf 138548129792016) (leaf 139647641436176)))) (.fork (.fork (.fork (leaf 86871619387416) (leaf 94568200896536)) (.fork (leaf 95667712540696) (leaf 98966247473176))) (.fork (.fork (leaf 102264782405656) (leaf 10201194520)) (.fork (leaf 116558433779736) (.fork (leaf 123155503644696) (leaf 125354526933016)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136349643374616) (leaf 138548666662936)) (.fork (leaf 139648178307096) (leaf 94568603549726))) (.fork (.fork (leaf 95668115193886) (leaf 98966650126366)) (.fork (leaf 102265185058846) (leaf 10603847710)))) (.fork (.fork (.fork (leaf 116558836432926) (leaf 123155906297886)) (.fork (leaf 125354929586206) (leaf 136350046027806))) (.fork (.fork (leaf 138549069316126) (leaf 139648580960286)) (.fork (leaf 98967589650476) (leaf 102266124582956))))) (.fork (.fork (.fork (.fork (leaf 116559775957036) (leaf 123156845821996)) (.fork (leaf 125355869110316) (leaf 136350985551916))) (.fork (.fork (leaf 138550008840236) (leaf 139649520484396)) (.fork (leaf 98967723868206) (leaf 11677589550)))) (.fork (.fork (.fork (leaf 116559910174766) (leaf 123156980039726)) (.fork (leaf 125356003328046) (leaf 136351119769646))) (.fork (.fork (leaf 138550143057966) (leaf 139649654702126)) (.fork (leaf 102266661453876) (.fork (leaf 12080242740) (leaf 116560312827956)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123157382692916) (leaf 125356405981236)) (.fork (leaf 136351522422836) (leaf 138550545711156))) (.fork (.fork (leaf 139650057355316) (leaf 12482895930)) (.fork (leaf 116560715481146) (leaf 123157785346106)))) (.fork (.fork (.fork (leaf 125356808634426) (leaf 136351925076026)) (.fork (leaf 138550948364346) (leaf 139650460008506))) (.fork (.fork (leaf 14227767375) (leaf 15033172047)) (.fork (leaf 15301640271) (.fork (leaf 16643981391) (leaf 16912449615)))))) (.fork (.fork (.fork (.fork (leaf 17046683727) (leaf 17047347326)) (.fork (leaf 123159530176596) (leaf 125358553464916))) (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 139652204838996) (leaf 125359358771296)))) (.fork (.fork (.fork (leaf 136354475212896) (leaf 138553498501216)) (.fork (leaf 139653010145376) (leaf 136354743648356))) (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 9] (by decide)),(m.upC 1 0 [0, 3, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩,⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 0 [1, 7, 19] (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩,⟨(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)),(m.sepC 4 (by decide))⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 13] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [13, 21, 37] (by decide)),⟨(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))⟩,⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩,⟨(m.upC 7 0 [5, 3, 15] (by decide)),(m.upC 7 0 [5, 3, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩⟩,⟨⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [10, 0, 24] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 0 [8, 25, 41] (by decide)),⟨(m.upC 9 0 [11, 13, 1] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))⟩⟩,⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 0 [11, 8, 42] (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.sepC 11 (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 15] (by decide)),(m.upC 11 1 [10, 9, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 15, 43] (by decide)),(m.upC 11 1 [15, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [3, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 14, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩,⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [8, 28, 44] (by decide)),(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 13 0 [9, 5, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),⟨(m.upC 14 0 [12, 10, 6] (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [15, 12, 10] (by decide)),(m.upC 14 1 [15, 10, 6] (by decide))⟩,⟨(m.upC 14 1 [15, 10, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 11] (by decide)),(m.upC 15 0 [14, 13, 7] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 11, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 1 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 31, 47] (by decide)),(m.upC 15 1 [11, 7, 31] (by decide))⟩,⟨(m.upC 15 1 [11, 31, 47] (by decide)),(m.upC 15 1 [7, 31, 47] (by decide))⟩⟩,⟨⟨(m.lowC 15 1 [14, 13, 11, 7, 47] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 21] (by decide))⟩,⟨(m.upC 17 0 [16, 19, 25] (by decide)),(m.upC 17 0 [16, 19, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 1] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [19, 25, 1] (by decide)),(m.upC 17 0 [19, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 1, 49] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.upC 18 0 [19, 16, 22] (by decide)),(m.upC 18 0 [19, 16, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 0 [19, 22, 26] (by decide)),(m.upC 18 0 [19, 22, 50] (by decide))⟩,⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩,⟨(m.upC 19 0 [18, 17, 27] (by decide)),(m.upC 19 0 [18, 17, 3] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩,⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩,⟨(m.sepC 21 (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [23, 17, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.sepC 22 (by decide)),(m.upC 22 0 [20, 18, 30] (by decide))⟩,⟨(m.upC 22 0 [20, 18, 6] (by decide)),(m.upC 22 0 [18, 30, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 18, 6] (by decide))⟩,⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [23, 6, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 30, 54] (by decide)),(m.upC 22 1 [18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 19] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 7] (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [21, 19, 7] (by decide)),(m.upC 23 0 [21, 19, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 0 [19, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 31] (by decide)),(m.upC 23 1 [22, 31, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 31, 55] (by decide)),⟨(m.upC 23 1 [21, 31, 7] (by decide)),(m.upC 23 1 [21, 31, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.upC 23 1 [31, 7, 55] (by decide))⟩,⟨(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩,⟨⟨(m.sepC 25 (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.sepC 26 (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.upC 26 1 [27, 24, 10] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 25, 19] (by decide))⟩,⟨(m.upC 27 0 [25, 19, 11] (by decide)),(m.upC 27 0 [25, 19, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [19, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 31] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 31, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 31, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 1 [25, 31, 11] (by decide)),(m.upC 27 1 [25, 31, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.upC 27 1 [31, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 28 0 [30, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 21] (by decide)),(m.upC 29 0 [28, 25, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 0 [25, 21, 13] (by decide))⟩,⟨(m.sepC 30 (by decide)),⟨(m.upC 30 0 [28, 26, 22] (by decide)),(m.upC 30 0 [28, 26, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 26, 22] (by decide)),(m.upC 30 1 [31, 26, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 26, 62] (by decide)),(m.upC 30 1 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [31, 22, 62] (by decide)),(m.upC 30 1 [31, 14, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩,⟨⟨(m.sepC 31 (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))⟩,⟨(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩,⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩,⟨⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩,⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩,⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 3] (by decide)),(m.upC 35 0 [34, 39, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 53, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.upC 39 0 [37, 47, 55] (by decide)),⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)),(m.sepC 40 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.upC 41 0 [45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 41 1 [40, 45, 9] (by decide)),(m.upC 41 1 [43, 45, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.upC 42 0 [34, 58, 10] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [46, 34, 58] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 41, 47] (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 41, 11] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 35] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 44 (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [44, 47, 13] (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [41, 37, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩,⟨(m.sepC 46 (by decide)),⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩,⟨(m.upC 47 0 [45, 43, 39] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 47 1 [46, 45, 43] (by decide)),(m.upC 47 1 [46, 45, 39] (by decide))⟩,⟨(m.upC 47 1 [46, 45, 15] (by decide)),(m.upC 47 1 [46, 39, 15] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [45, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 53, 17] (by decide)),(m.upC 49 1 [51, 53, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 49 1 [53, 57, 17] (by decide)),(m.upC 49 1 [53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.sepC 50 (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [49, 35, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 35] (by decide)),⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 48, 36] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [52, 55, 49] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 21] (by decide)),⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 55 0 [54, 53, 39] (by decide)),(m.upC 55 0 [53, 51, 63] (by decide))⟩,⟨(m.upC 55 0 [53, 51, 39] (by decide)),(m.upC 55 0 [53, 63, 39] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 51] (by decide)),(m.upC 55 1 [54, 53, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 50, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩⟩,⟨⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 61 1 [60, 53, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.upC 62 1 [60, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩,⟨(m.lowC 63 0 [62, 61, 59, 47, 31] (by decide)),⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 5 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 3 2 (by decide)),(m.bitC 3 5 (by decide))⟩⟩,⟨⟨(m.bitC 5 0 (by decide)),(m.bitC 6 1 (by decide))⟩,⟨(m.bitC 6 2 (by decide)),(m.bitC 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 7 4 (by decide))⟩,⟨(m.bitC 7 5 (by decide)),(m.bitC 8 0 (by decide))⟩⟩,⟨⟨(m.bitC 10 0 (by decide)),(m.bitC 10 5 (by decide))⟩,⟨(m.bitC 11 0 (by decide)),(m.bitC 11 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 3 (by decide))⟩,⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩⟩,⟨⟨(m.bitC 12 0 (by decide)),(m.bitC 13 0 (by decide))⟩,⟨(m.bitC 13 1 (by decide)),⟨(m.bitC 13 2 (by decide)),(m.bitC 13 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩,⟨(m.bitC 14 0 (by decide)),(m.bitC 14 1 (by decide))⟩⟩,⟨⟨(m.bitC 14 2 (by decide)),(m.bitC 14 3 (by decide))⟩,⟨(m.bitC 14 4 (by decide)),(m.bitC 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 18 4 (by decide)),(m.bitC 18 5 (by decide))⟩,⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩⟩,⟨⟨(m.bitC 19 3 (by decide)),(m.bitC 19 4 (by decide))⟩,⟨(m.bitC 19 5 (by decide)),(m.bitC 20 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 20 5 (by decide)),(m.bitC 21 0 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩⟩,⟨⟨(m.bitC 21 3 (by decide)),(m.bitC 21 4 (by decide))⟩,⟨(m.bitC 21 5 (by decide)),(m.bitC 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 22 3 (by decide)),(m.bitC 25 0 (by decide))⟩,⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩,⟨⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩,⟨(m.bitC 25 5 (by decide)),⟨(m.bitC 26 0 (by decide)),(m.bitC 28 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩,⟨(m.bitC 28 3 (by decide)),(m.bitC 28 4 (by decide))⟩⟩,⟨⟨(m.bitC 30 2 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 33 1 (by decide)),(m.bitC 33 2 (by decide))⟩,⟨(m.bitC 33 3 (by decide)),(m.bitC 33 5 (by decide))⟩⟩,⟨⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),(m.bitC 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩,⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 39 0 (by decide))⟩,⟨(m.bitC 39 2 (by decide)),(m.bitC 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 41 3 (by decide))⟩,⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩⟩,⟨⟨(m.bitC 44 0 (by decide)),(m.bitC 44 2 (by decide))⟩,⟨(m.bitC 46 3 (by decide)),⟨(m.conC 4 (by decide)),(m.bitC 47 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 47 2 (by decide)),(m.bitC 47 3 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 49 3 (by decide)),(m.bitC 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 52 3 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩,⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 55 4 (by decide)),(m.bitC 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 2 (by decide)),(m.bitC 59 1 (by decide))⟩,⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩,⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 63 0 (by decide))⟩⟩,⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 0 4 1 (by decide)),⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩,⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 25 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩,⟨(m.pairC 2 0 28 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩,⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩,⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩,⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩,⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩,⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩,⟨(m.pairC 4 1 22 0 (by decide)),⟨(m.pairC 4 0 25 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 28 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩,⟨(m.pairC 4 1 38 0 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩,⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩,⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩,⟨(m.pairC 7 0 38 0 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩,⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩,⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 25 0 (by decide))⟩,⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩,⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩,⟨(m.pairC 21 0 25 0 (by decide)),(m.pairC 21 0 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 47 0 (by decide))⟩,⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩,⟨(m.pairC 22 0 25 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩,⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩,⟨(m.pairC 25 0 28 0 (by decide)),⟨(m.pairC 25 0 38 0 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 25 0 47 0 (by decide)),(m.pairC 25 0 49 0 (by decide))⟩,⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 28 0 38 0 (by decide))⟩,⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩,⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩,⟨(m.pairC 38 0 49 0 (by decide)),⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩,⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩,⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,9395408897,5100507138,9395474435,36243148804,37316890629,39464374278,39464439816,43759407113,39464570890,43759538187,43759800332,28589718409230,46181904453647,151735020720144,151736094461969,327691245096978,362875617185811,433244361363476,362876690927637,362878838411286,433247582588951,433251877556248,332092513292315,340888606314524,464033908625437,393665701318686,464034445496351,94567933251616,367281180872737,376077273894946,19596021795,23354118180,27649085477,57720213543,62015180840,53959954473,62015639594,57718050859,62013018156,178140481753134,195732667797551,160547220000816,195734815412273,195732665831474,459649822396467,477242008440884,442056560644150,477244156055607,512428528144440,512430675628089,477242006474810,512426378563643,398961164933269543421546557,58794086462,63089053759,55033827392,63089512513,63086891074,34536232497912903700548,178141555494981,178141553659974,204529834561607,169343313154120,204529832726601,239714204815434,459650896138315,486040249208908,521224621297741,486039175204942,521223547293775,521227842523216,486039173369937,521223545458770,21745864788,25503961174,29798928472,21206896730,59867893852,64162861150,261707122053215,490440443531360,477245765029985,490439906529378,543218612277347,490439904563300,490441517404261,486042931925094,490440980271207,490440978436200,34536448719079703908457,244119231500394,525629111111787,543221297156204,512434432610413,525628574109806,543222907768943,525628572143728,525630184984689,521231601340530,31947657331,33021399156,31410196597,31409672310,31408623735,33021464696,31947067513,31946543226,31945494651,33020809340,33019236477,26577834110,26576785535,22281818240,66311590017,67385331842,65774129283,65773604996,65772556421,67385397382,66311000199,66310475912,66309427337,67384742026,67384217739,67383169164,60941766797,60940718222,56645750927,302267762492004626020765840,266113224183953,266113223659666,266113222611091,257312835670164,257312834621589,257308539654294,556419732115607,547622564827288,547622564303001,547622563254426,556418657849499,556418657325212,556418656276637,538822176313502,538822175264927,538817880297632,266113761120417,266113760596130,261711418069155,560817778692260,547623101763749,547623101239462,547623100190887,560817241297064,560817240772777,560817239724202,543220758712491,543216463745196,270508584964269,270504289996974,560818852565167,556420268658864,556420268134577,560818315169970,560818314645683,379611858025047785011482805,3723878398533908715133967536311,275657520292919820109484216,295012731564574974149791930,27451673835331179581629,309522645737434884140306622,295005647204103767823323329,3367337155829698736959615799490,1851340786573205404646491160354512563736771,30506011840789485172599468301488324,311907879299243541086212294,23909610725211147210951,2416152777,4026765515,6174249164,10469216461,36780085455,38390698193,40538181843,44833149141,3490025687,4026896601,7248122075,11543089373,37853958367,38390829281,41612054755,45907022053,129756600832230,116561923903719,116561923379432,129756062912745,402469848453354,398071264547051,398071264022764,402469311058157,402469310533870,391704363136410020340699375,391706724319651455163306224,33650680691584670011633,31289353326164871090418,33650536567599693697267,33650680691583862575348,394124871286943072905269493,33945864629959086248182,191337842970871,200133935993080,186939257491705,472847183614202,481643276636411,468448598135036,481642737668349,226526510551294,235322603573503,222127925072128,508035851194625,516831944216834,503637265715459,516831405248772,101210296582,696978714916347683765328088780951430402315,2525699946428766109927489310989,110874169614,37635807919851809476880,379619974628471217820340498,305892768649057683332469012,257527913381994995692802326,116241502487,111947714840,110337102105,111947911450,3733767402735228284338795843867,3060334074553449714211733901596,658865096222756303902982649870322852565277,80427868161524523740622294796955423008,114094936353,473913975381508598435877154,494455678061052546466844964,24339961177120204072243441976840486,24339961177119318538449310005236008,23041778044314926414897535674814762,2535534551182010454857556201771,2060145022143449308805405741356,113021456685,82956423470,3050424500902124420003460845873,301056917940763964056211763,24989077512599129068293972283920692,36750364204313750999350,278084965896596592349352248,31288614639056880046394,3050355591687630447788254073149,113023684926,110874038591,2436495720376259463441191375168,297423793991242605182685505,309521760167592166357209410,28042366043830084112708,229723062631056051436032325,2535609505025548435034754519367,478750269027835068952154440,3819501137640591691,101211738445,37783490022612003590480,308304126367774272855937361,113022505298,27747218134252147839316,2535609513438380717716632736085,37783417958417406103895,309521760131528172886528344,2535592580064073812629827588442,24501764877506079494713451443851613,470287788290532664729211231,20771653705709708188292620749050211,2535609513438380711120369062244,67797605706495997883648211980384342376,309522645683378482124132713,309522645683378482929439082,84567036268,3119739471842978618173023195501,664302963572076130396118206641637491347822,309522645683343298557350256,2139382857244862184151906390385,2416744297419774144189433155954,309522645683402684265075059,20771653687573164220604610439745909,309521760131563359674536310,24015571433298488652639064568369527,233350725533615477018628473,24015492190628864552925920927945082,105505788283,170161387157184808187556202357419348355,309522645521242299274334597,111948763526,301056475002715806500065672,2535602251470738833650763174282,3050424501049752422387882791308,37783526058004213338510,2535534550886862543083012657551,309522645737421677652578704,2416724951802412891149093212561,2535534550296548722723844034962,284130628156466261864092051,159526589476767630189809071028414845332,82956292501,3525797111177821447951515521430,301050276302176920407773591,114095002008,2941500292524776632087035253147,1611657717199513346395498225260609390678428,295012731672674566863458717,101211345311,308304126367774272855413152,309522645665377284733538721,3050428136091370625695795515812,2535609513438380695726400180645,2436495720376259463441191571878,2466273982050450724810612576679,308303240906033336071000488,37634654943360616010154,114094805419,2535609513438380711117683921325,309522645683349892941975982,309521760131528172617109936,302266581756288516842918321,3050406367162458202950262493619,309522645611314291016176052,3733781915305984538622387294645,2535609513438380717717438042550,309522645593277903078920632,33650104160455031427514,36602664210315653419453,23204007592449161808782309384982975,25475914766626949163754738743677377,1911597051065744082589133181381,23041728504950476403144989771960775,24989077542822864908519858592584136,70456386216624323759461067773664432588,23041728506159402222755218484400589,309521760131547963826409934,111946928591,372358007887384040822149585,115170382290,3367340786149004507199608328659,3050356800613450062417428124116,23041411585044945912668983036088789,116242420182,2436528362258832773967503987160,24989077512599129068293976579412441,479958604479581744309408219,70457359891139638563532955323616924126,115168023007,116242682336,504130922225378620865122786,1938453072505124126963317885607733932200419,3733752895034952956850417570276,84567101926,73112570400034631188710815710216786408,2535602251470738844647758500329,2535602251470738844647759024618,22716853402797709424417319644860908,22717170333583424789525594194350573,2416735828444972180940004954606,19797899912666431536179420566295023,2535607095586705494845100036592,295005647204108173386584561,114097164786,4209150892753042071183292895731,115168154100,3119720129029576518541408604662,2047375332365407694500056957029573159162359,2535607095586705468456820969976,195868859424670205243167225,101209379322,2535573237251068093547833954811,2535573237251068093547833954812,3723878398533908723922275439102,30506011840789780536651033703387647]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 777076670632776132328352534412311218296105402251420112443098936236363830067191773558479451166851866188947360235380317164356189161655929303075888963703449543846104236285745769942699231357423942012097907121672929972405340087981646310564543343361816454770600169458699504524997665742384967297837504534156699941748975579149220179354669993674272961657463880538718305044678526338842713836711439707297072415363019850861443703753080360820119685314878282775893504292215936694767982913454329306033372873133506528226806742769299546230846198727533783626716169213904301443579824499086409534878291270043801003460173622821217682378338952094503857505387945569251588611458175587821485095017323692245028335606553622012849469088360946374841057608074571047320773428704822264761609443305892602903032449035649227456229792675390723844891233298538035402282719219282657870481413313214161867156678741908476109690497580005961659559776018178005103244114007400402568893932935484954888084092258558683250523361056367343861096105818677613200265592505163937130509447742900461029044064413688390572123003501083861639630569487077038194821823627160797735214823908408602395608522449015060187736060103780579415049975030126648932494348425597666517003981250885876531547283521053044751430162613268274105940503389570860849505263695604296569975521971369962899832563295280533277146267455283113369261884149595524699501782520034326796635102752729851463366924115348856313727558297558597696969508978597913452877183095415224261318883930881356918745205674948046321733989253468568216370459950706038760993603729190679578258536225465368652705066859508996832908026300816528621513867325787780649723947320913571475907102093086412454904015196478521706283700236598692730912095535695093395021775339642922691015807272131240356043123280933531087763822618280052660046089518799527520533647836489988306633604881210839917185898911258565867268139443149156734616463555106479248195259057780854627402593751778929979369515102175449621553194057651225018638079840813820870389403370839458898897736376815609934984764506242872339039261547801538991591706638373140493902818498257320847574383582656627432125328622669555137062385263845850539858750317168406985567226174585052016406544215929191988620573592815208066887272513247354078866396701857861494202152126016623472748970134678539143997692793635096943075741104384887755168543332105914246864391288015892553865158546367585837745292691305166999852584115133829414393929044202329218171462635383575160586584377164041535523376356812607507026552177655423553189859632260965514936442947133175524028222494886344178696468234163431739413481399090191533101395401103100886078748787148542379893217047521307967586427003345534572059751378651840546947688654310700711880425786458211080816926184407538025178359750870241405637902456895217744433605813831815819665789673699551723602235676080689421491735605236448687408976349066307004252925564944464296376617431271742800945484309304206245968602053214279245403073614676049790664737654641459173749971605743785838325617572168842127110623100920044185506366670755663170302115012162625576263160416422709016321394192076524242450095032424646062988399773772127724693626497729813280406266380118843863797135817486349636383456329022968700475036828174597349729477937012733852870967201064718521651693870347021923551065554834013381368618127207549838923713966673762170161316184741802642359752781858888962047418071114577388721561389604278675566512470826410872828924467720919598233582716722513751845166798008667937186487566401806445445034521937114010379575939059501058485367454299090531491958178221671145575698543091746303268874410759698603969640130874359222224387124085010746818121762653939419984056587106308076651138840338097319150633183766888335065311250825061907053535536965643460806356022333384139007856369435571314900244594889062582471293237504869267225016080194065806486256754088258258931135333622094155735592022110825667191883007937874151215039763191875019588294925571012975616850212868157854349412058436399860043927660390690878828839648052032711605393643186640292430441654953695181908546739132194334324075412410212078956171698314828595490755026515034683039210246534104780416618860014458248266310928587093961565064426436334808831225325660886094347796805622326566543038405088947060856157264851511583570088087249332666770686231286530536320748910015733960788773010510184450)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3723878398533908688737902825984,295006385145928715806052866,1911609144309554043844301951491,309522350535497500080345604,2535534551182082505856403411461,2535534551182082505856134976006,2535534551182082530045391049223,2535602251470738844641315820040,309522055369566930322854409,22717170333583424735482398665904650,3060299007143878265344639767053,82955506191,170161711725250023999448101722733056532,2436495720376259463445486866965,115169989142,84567298584,2535602251470702804849449210393,85080409535686973115830726668577968666,37782661267909240623646,23041728506161468258095874416710175,77103986340849304360926141043612717602,28883270503974387380156560709915172,3109780340941191465814249509413,111947452966,113021063719,3070166259093691429063660081706,36749337333016075899437,295010370093037178250170927,305885979580639835958940208,114094019121,309522350517430315079471666,113020539443,110873252404,295005647186089369313841717,249922448552422044946299815446302036538,24015571418791378817272311907095100,24015403004543193405155310282773053,309522645737434884140307007,116241764928,30506011840787714231125196656087617,356648170878889568489378372,309522350535497500080345669,170161711576679084807252128961443926600,111949288009,2466271563903663596975080739402,2416744296976998214634350711371,3733767407458171298338078069331,189424401348636873194902144500269453913,658865096222756303902391921652823510094427,489630011036498777707057757,70456386216624325530816945786311742049,2228553225847625515833628430949,454574999821002989960434279,379620269776376397172642409,36602447773617727246955,304682955638110932312691308,3723878398533872701733869458029,29938104371886057809117016161915508,696978714916565614411619260651752140182135,696978714916565619247766071640161929794168,114096771705,2436495720376259463439580762746,19959772940113096557003625862894204,29856974733472189105270564448539261,33649779844097590301311,85080409535713575534448343484636205696,36601258895891119215234,23909718829193849737860,2270441056083287990353557031297974744519305,34684040540910610682507,33059484033738884518541,23909772878986988360343,32321614270791040504473,303476393019612087007187610,37191554706249824998044,32026394321216353145502,37486702611429177889440,470287197922664710911759010,295012731564574974148907684,30506011840789780320504635842138789,22717170333583424789525594193957542,30506011840789780536690616122512039,33060384698677232177833,170161387018506506468455456744780272298,170161792597375149326935469270069351084,170160656940913015036217478916998107821,20771653709331762704142295367619246,20771713130453648402395490525581999,20771465502551239279057747935433392,170159358708222711126484595599915029169,170161387048231577620373173231452885682,170161792607284714860990719339484091059,170159358569556499699012063743539352244,170160656792329983339558712860095746741,170159845426626029152545229647474791094,1393962082374445952014185685257181921743543,1393962083591568830285897416775412358255288,391706724409732243803738809,170161387018506509420114718494101017275,3644650234838908650420291539645,188758245818256041771140290495912907455,32174472685761461818048,34535655966782998516417,33945143970446965805762,34535655962384952005315,31583672463447323906756,29517817271175069602501,24795162540335207420614,29517817253581004346055,30107896891158669955784,30108185147923906335433,309522645737445879256584906,31436639013189729227467,170161711745029255791847656571770180300,360275537912893099765469901,340930363831959589640278734,336094069753274360757031631,336094070185633119124132560,319167042135229309839872721,355439244482743809409618642,423142632894712303955415763,406213243949297436000260820,324003336069786156507730645,372364058473490014717514454,301051014243997462827766487,297423793973223807016080089,2971186666981249111185874326234,493256788495342665231176411,4159626034822479776645955523292,4090253029095270880087980479198,4090301392622498481251604566752,4209143638755366494641562391266,115167761123,115168219876,113023029989,104430670566,104430539495,105504936680,475112864947218479671546602,475123491568991181428036332,106577564397,106579530478,109799248623,109798789872,20771505121468789985495425749029617,20771505121468789985495423601545970,20771505121468789985495419843449587,20771505121468789985495427896513268,20771505121468789985495417960633077,20771505121468789985495421990933238,20771505121468789985495422527804151,20771505121468789985495430043996920,20771505121468789985495417960502009,20771505121468789985495420380320506,20771505121468789985495417962861307,170160169955072327561178569517454267133,170160170054124457288977238580576523006,170160169955082000591229128813597823743,20771703211219954993690113227035392,170160169955072327561178503546755617537,170160169955072327561232632504192406274,170160169955072327561178582711593997059,170160170014510376031845069783804416772,170161305928483383668219232821807158021,170161630447037042094946015977827865350,170160169955072327561178565119407690503,170160169955072327561178521138941924104,30255578934535570723593,34682797512225863111434,4863953572553265933,4863988756925354768,2535534550148812603159622914835,2535534550148812572373297337113,2505892906980683557664488035099,2505885652097600298778958631708,170156843293237845337274970937451025184,3733896767833694501869481628450,20771465502551239279057756793803558,170158384855413806339434144583052301096,1393964741236194686495296623285808333263657,2476148492572930182314990342954,2416735833167861145145346495275,766339125169326325926941696211851828482050328329392943,20447046011897116604632826269274929,93546542648740630076530833824542979023908257665842,37192960029468036305716,11419255706391426855925035618332662243734262582,295011698492852656843920184,696973397598874853089400212353379520746297,696973397598874853089400212283006481109818,2416739461273719753907621892925,229723062631075843718976318,11419266603402536300665361388595065831290770240,170156843293235427485635741679101547332,20771713135289941976664365661623110,2436525944407211570107343934279,93547256506735151112503969845569273211207234294601,170161387018516181416967445886204318539,411048357058066173695497037,26566049920812311679823,373576969906822835255120720,304675872088272261455188817,2535592580064181918812093322066,277153449070441320806481346283101098839,91546620762,85080409565402373451361176314947867491,5709649634589860699391478786239914146945471336,2535573237251068093547833758569,2535573237251068093547565323114,16772098718084716120672189343005754373509878638,2047364697973484414159784232609026472022896,77103986340849304360926145442464535409,3723869935315049452601081598834,23041728506157336133369171758682995,696978715322273223973710376501422668944246,28883300214535773545715035251446647,212794558696989165732795256,24015403004543045831202720606360441,3723878398533656513547049145210,277153449228916991009379161167478526844,24015571418791378763220315990954878,24339961177118137820708011818652544,93547077970087850516972568518566043627701888029572,71783180135054858235495241966531974024,304682365432396758633714569,29856974723800044570495395517993866,24989077562165678022353925388538763,2535534550296548722721964987277,170159358708226337903943439487439147919,392916535835196397548016528,1393924860258263850124842296214806551204755,20771099034819958667077348381823894,36601637270827585770392,37191933081186291553178,23041728506159402222755218484007835,549962108708018707482251286044621739856796,80427868072397680304756257846635303840,5174273840196140618334971227265175119138001825,82955899810,3060299007143878265346250642339,61149356139072222536005628373580256164,277153449228916991009307096971806905256,36306615475246240863146,82955768747,33649959783549092664237,37783490024808610927535,5397330286194034046030184284904689299286594504,2535573237251068082550569997257,2535534551181992440460926030794,80426732138609165279380033112810230737,658865095573719212305854200108931993080789,309522350535433726526886870,9898816217095866442381053704082393,309522645737421678457885658,95841588187,3060328028448395935792596390876,647974730604253396554873610189161915618270,11419359160206906871769469937957366055312495583,2535534551182082530049686672352,2535534550886862565077272663009,2357271184491735884367112213474,93547390251309998685673474188510656021551254541285,307100218566825491315856359,11419266594762554219118639390494904466014147565,2047343430893508856518516177117276456227822,3050424501049698372588841571312,22717170333585195676965467746669553,3724005335744968292979558847474,1393964077190223101554977387270836615779316,3733781917667456045622029194229,4107742508908418038,1393949454383997160679718124309262127535095,170159358708222708027251392254155101176,11419277465186832019235327577394038103825388537,11419353717683608376422247269193595225829676026,37045314008291889779708,295012731672674566862410749,272040779520359225272964094,32911838036754411623423]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1609215891371938231938975866560464783013890780092874329923588243791803237292428726939206676725692748603174999362425763698894348136609919863168497536204871168738439686291362753642144655284454895606666130267309748177212344429163574130700315302390968790690980694301495145411279943512331747333573658205190955045903900547919803962915843626813964591796432233058725994493695175535783984232751421028261138889170628942720219603608030666074547140596380288334318842180283032530342472261659070301627855419178116258739305756611827267978994451086194990362908057980174977050382467676504102667508332199635390047260404215504053149465911410348445046739202398715726690882577123000244550269115712482169464285229924697365619552433982649231950332786555274306193111421863084099192511444900880439660228394566041256832701380071325497658400065946048915963660548045152752077842652076303869451121088921486169054225124016762259210712624153781220894664591076387132221744631102092940801255333472470459817639252999532645758141162816466497925612549839823831868659415286255422017152099446803937512805844698230918174311363213684521945707938699173189020099981688139774268927601714816560931220068586301692185409386694862852405297961749557554798951809927980966603604666225557255288185345261567205672362732516358805171130062502506241988938053082376080840895687511303045694250441065878678569925453038327933662697693066949730380427289879080067773879507659037575651225833711296257531577282101752314072407997768883470494476437258712155151734572762639302621881082129959377263897019216213590501149678984886399157713614572838560292747421272368029899992171735326611505820866040955457920133543612405164170980064744174707598354299373657853396469478203406442840707204526655899473375723982539173410929364488250340318069694742164761089172237295070775571120560455911368266557519891990296815152836496743085061513259655336712567524440940016246387542813250342508164717391906479684367705535228397583285663910844128463201562108257307304690540238280246622883140818179605109993637432893033196558828027483509270440251171001877045793470181887264252487767695044507763103341263017264201451145096503285021667936474651152872177486282770987453594121694047734372794988007670864622360030532825203312023671727690000274124706375022428031958560921759534356829672470539740222029455632911453779895358144597235111626014879392257246064229265706032326413159550441715155829129930046632882603163110423978473124080606998775983306964198424327001549831725956076718646770219610692434771356272153290318496268266553489190441255562840824949628015556219883618193610609679553506409452194446020587950171632902141918826092245383520721603728413874785209653013674856513113488369093287430743893549122698568162488662780851990970972833932240482542116068151548766063354378564355427132772195944319623111059978697306935486240029948777519282370623237351848121501674080194922598202515630218323042703730414211271577618535086897178498085826285365292309640592951215145074476517201454588799605076894798009083073421185670897227251933625962422565605403177278738569851462949128756107815754233905981351987971954344511842340586117933837224647543564909881957938479050305486613173211854295475449065933915376669161486497501347898224748634069354128395933341544647041619089651207734324640591865756524393647157421764901992200557804281029548113610543384347233230463612683717243078600157748464160757233166521412429923460431146539977892642516622918962963762842865840378960169179977455473624928667607606251019894074138356600752024342597692778469321443830840196000754189135284170559853503452638810764559075945936016142465295921782525992870040070055847054631864925118657351000467831469271276612581149023702295150680960216861265363973427261381657946740147445328150321909037343149516174986203711975297478093247039648451076222323741977394093299360516110331401675801944903732287525631768529138399865890633424338315490868294250586116711531080)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [295010370201160965587342336,93546988805215359798898928208736584321759251993603,309522645467177112707240965,309522645467177110828192774,299849025210844260129281031,1350402617231220314772453588674158735266824,275662537807290264305570825,37487080986365644444683,1393960753714506188805126134953239604302861,20122596786517113258000764537803794,24096770406033785638477357816878104,696978714185903634628921937929201616294939,2535599834652171315704401695773,34831632655242214118431,85080409585228759254296400410623382571,93547479514185142739070309301389096437710646088760,168822178809387606603971444087015478330,337305357765055501694080061,2535573237251032055952574288958,93546364357113917198318654529987183904555297346625,22067737067318784428360186361943106,7356864646146765486852375785961847528991180199388343571526,2416720116099134423836301366343,736385646435851453441022134830014390995975022057886798,259947093583189105867265104,2476177510334664067738701993041,3836152894397205858900489783390719197829010514,24015403004543931401038843736167507,1393966070788699087697292824158369447089241,20690514167402745472228194331530330,4209143638755366494642367698011,34481304692310739782954165007094876,301058541308287839143498846,28883300220580402643788181124977759,11419337390112333567640556922609144089347560550,36602375944750834127976,34093618750726335108202,170156843293245098892192658712499459179,309522645232919560387007597,2535573237251032038360120005743,1393962083591657923281771552833395209737330,24988522910625383073479552463049843,170159358708222710683762737830885790836,24989077562165678022353925388407925,80427868191265314913304215336900891770,2535534551182010448260486435963,20771713119576857800725985287410816,3423140386208715906,24989127097901136785827552086332547,73112408130840983329384587631895942277,309521759915285021760066695,23041728536384761700718761183351944,188758245887610907264672341348112569482,170159845505859027370088025757717566610,167497657115120075139612624473637950614,73112570400034631188710815706995168408,170161387127464575837915969341695661210,309521759573011450078991515,17525824341162468728607610947966110,261155133526676654541411488,222466703393909317098968226,31288920883831541240996,233349840089919731243095205,304676020545159103629890728,298631686324746573507531945,24340010752750362402902629859857579,23203690676168195185877944975692973,2535609513438380730910772794542,2535609505025620494827547694255,11419370059877527023106503540487192790970602673,170161387176977338606819507481964647606,475122605873060868218033335,67798741600669224645452894423341995192,24339485793635942417321298967958713,24339485792427016597706669793252538,1393964741236194686493673129608355576222907,80808416444,170160656940913015478939336686027347133,36602447773617727247551,295009779797257610433041601,24989127097901136677734560738088130,577178715886279451109385750502753301632196,28485195987994196284613,1393961417436008766705761641601685162562758,309522645683402684265075911,631635859755516942799583184777927449515210,305893801954896804196717772,32617194543530491057357,20771713137714582828477245588116687,170161792607284714270316584614330569936,3060335274918953139165031371985,309522350427382521722148050,170156843293223337194421931659279406292,2535609513438380704522493203669,2535609513438380717724418381014,3050406367162404153156858975447,3050387024349290319090063021272,3050387024349290319090063152346,23041778062448813709110373809427675,23041728506159402168703226862933213,90473403615,1393964741236194686493673129656734088565986,302264220284781517201020131,238184952586128548187149540,1393964741479623212191972848051418165548262,170161792894503730560059084005005268200,2099763938661282206735015777514,479174071467806077403963278084087413871853,31288416254140858668270,362686601186334227162305776,91545703665,275661652363574724636480754,275657520292902210743571699,4413800345921787128,170161387176995477069626962895728022780,295005647204103770776638717,295010370201167567222084862,36749301299813494134016,1393962083591568815778787581399862261781763,309521760131528181208061188,24014927624686742370886763183379718,33797732162838648165643,3723878398533872664338930373901,309522350535468915194991886,37783490022612004640016,658863766021046400477284489219673850254610,67797524626382444011397843746247808276,3367337155682124784364033807638,24015373314535170207209913720804640,3723878398533818623342425707812,309522350535486509255922986,27585225986602111447124855753577772,34387757689040325973293,27585225986601521151314490605311278,1393965407391744845351801060823626139243823,307088411101201899805119831,766340585198880332205977800339827730512853728064607662,478752777568851908727477680,2416692306082340262380816700849,3723878398533602450560311924146,33832128924828120125821589575046579,24988770503469386293974805406062005,93547211888905882959132346790127552037499592185270,1260165177169609706096111527340017896493736958324053432,19797899940475415060339222150616509,20771713119577005320567209178240448,2535573237250959996159244408257,4090301392622498481252409873858,2535573237251068084749592991171,28189921856644709291460,3208861485036234814373688153542,25475914801685945668672159140976071,1393966071843542899028699037384933575169480,19473341744925124201599600853816778,304685907621590059403482571,2060165573882382757501375747532,11240925961404635795920655647190895207744706036,196735561181581219042491285537764316662,23557380221880786416872563650144262322077959233900072027691989190751989224474570528255]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 324969964960053460581073417114797530375033952065505879434485789506371145573895820956148829968466242518925212303741329540310835783364781820218446469881313465554828986599961033191096281752981669433639025717477766692787266106433645349754603150319203384122129648105995835396413834010859078337187852992866290146917414549152626851145989737425127377006986573852088642326589292983073068703089551230798946287890681119093052861355958583111210428320663273040647874176686901341072811370041881838383754866667535771048945309304149640230685591865972457994683360078198832535502237004402835438862104582082959933762111616762872619013372942430462370256643735233091372446423816062005473196769804608376363852481256343103220343868959618888119388882133246448599292971586602001206895308701004426109143055137740415670391338375609209360564936216291579346969465640668498017747308386551519832262048392227980341369201122092979410175734495255694804819004173166567627486001669698106645396911239069518667798720545626238069240027981763827806713880874042752804800254026946610414832224864071939541434677411086464194989892351581915289561788781322172403247929486093244795505141863745895052605853206708567448980473257548731656479612725579887895045425157098444214296704661363859552136841437821446984291072685773037017140490698992530984746236543122726545566491658093314864934912991906000290985773735046191484137496873315601689332025024677804969827519196072351879488480814784189562942407833520481683730571104560959010560350891667130562066085912367972888110744125954410952962955765239685977849320179096665366485180860870248482597309101414759877024495652542931969049486107130278438522426780594479364560155721975523904006342302848446847260206474603428668704124924426223239171736497572108776289849886065224561778823686999577824525470711933480711962585390508086314920403601931679295886792487185338988554456029073925200885754135420113533664535308018648950296557136223738214922147678684105599954024778900756578206754765078369285458144262698722643494803596441908090455963946025427449269153781211875467085401702407132315438513882367881673607863148969043032556771620690581246472884442495072428854956070441871388083483065694650201815613621897306425974018512537171698163088579898119506754512785862922771024825043326996268900403003219024733236109911279660719247921906110560467059348006555598138276565971113529760944679202928173672638594580024730757338344061064423742363697465050781568152356322056423933929471563565085986210045068329519844797120867797088655419201978595582915654481054375516784779228337731900020263840312516934605673226024732614805935814326681491943266531192930104750249142642063488562553399499057653380288353595927031619094530099169720992981847144194697401230138028471942055985263785564773175147984720878469245482128291703719220394028579726998836267656812891623716452937587711897093318851152283480729460313766741907668817878630206462396288471252482599052473385519988548840065850468551257001641942047941408999522673226393395751736739791978535779717476385026357186647246249389089426892903385119674174105874583743966420400682875729513279460045722400102023657591823575781829245373223665548032952127284357364236724916225783382546829754088760514103836886374735872726638898714574286671898369809440279613945448765989817483333787862233943471431241746768543499557360563718070821385387994388633124447488544290987885521158496048332463625305509800298185583184520330987476885243354068302733363452077663151121916853880762)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [37634835091749663348244,251485055405562098671294070,51428197180698687242941337511635341095870863365478816848713343,33797822254624552359553,276871759909884328860096130,362693684952237913229596292,22717170333583424771511195684869766,3050430544645670673623737472649,37192960029470452225675,35422018535405181605517,3050406367162404153155515979406,2297888753102746234897924626063,61149356139072222536005628373580420752,39881383658228796870685496806610441874,326708294928299440483630191592222973531795,2535534550148902617972999853717,20771495232457503999212441372137111,170160738050725040740802844434582345368,37783417916627104863897,37783417958408547636890,170161711606399317894527935540800919195,170159115180636419142490657368483763869,309522645467177113512547998,47815762257045511870111,305895129976440694243202720,276876482798848542256010913,302264220284781502705276578,170161224818665306250625718101280233123,2535609513881102575493447620260,276872497851709278186280614,170161387127440394222308542788411528875,2971186666095715317053902722732,3525789856442185959491767670445,2436495720228649453464509322926,2931588307957733810748174931631,2446459694656197445091262076592,3050430545678850488933465331377,4209143639198070324804252407474,3525793483957514632296224036531,2525696320241621097392370751156,3050430545678742395942117086901,2268167311384726566704895465142,3050387024349236258299932612280,4090256657200985375872209491643,8600633083084024112648552952436412,23122858178429835316226752189699773,23041778053986333224013949181925055,33831970449157917228006705197618880,10385792185696870026159227760056001,23041778062452503310179474363815620,170161873875573619103565351852227630789,20608176124192823071773857920718534,10385792185695836269885367168308936,1393966070950968268045935008827025978758857,85080409535713575534448336886492698314,80427868112026271033429461185101338315,70456386216586847059251190246918002380,80427705813114802182217774076443367117,77102688553871819059429653044181702354,58492928645972421558100986094248957651,696978714186309728532488657483610155030228,500954137036049498684588010755249750546133,658865096222756300276205136945853451867863,1198451699891823006217954694874,168832077120498566089486490802651797212,766336932560020284134721251508420774694426520909190880,696978714916070380360382073191302124803810,28485195987986680092387,2535602251470612715264715298532,2535609513881102575485661976293,1743228743095197694121862141671,631639182581701491216328069953291956655848,2505874764828293120124231489259,309521759915322405422929644,430393531643407235837728494,1267796893830737750308275656431,11419266603402536300665361388595072430776456945,299847252287462861926733554,372367009952535204732901108,309521760131528175302448886,1065605694123323202886403400936096342299163153603368698,20527977554524046504172320866473727,93546988805216024656424385194893043872658515498754,2535607095586795531661597349635,1822466577016127052733388953348,20771495216737926389180940400137989,1393938153349547816964009000255724551804679,1393964741236155062741009440553311732635401,308304569071606643158718218,2535609505025620492624228816653,37340209683300512241423,2535609505025620470633995998992,2535609513438380704520614156049,299849025319003227543574290,23041778062448813961316353404704531,3050356800170584100455439963924,170161711735163216163064005906252863254,28272990846016683966107216603572402860723859420579713575104218316529375022,309522645611292308568741679,2535609505025620475032310945585,309522350535486500937537331,309522350535400734466938676,276871169560024181851690805,24339485790008722218605243905120054,2535609513880958484486842881847,309522645737445878182713145,305885979580635433348994874,11419337383465138784563463567436969298039347003,85080409416844729344488270072202434366,631635859755516942799583328910709858899775,270826097595949486737200961,309522645737434879845340994,2525631029834655677144770385732,11419337375486687477512401919047351423740778319,307103758846492565115541328,4107678716832421714,275666374730057602871629651,32322569069099636365140,3819448340680709974,28558900518836120726630953609336663,4169507788863406813614909298520,2258198499187486286597552510809,307100807313368986607195994,307103760629918017554519900,275666375792860923899844446,275668145167014355499390815,33832128924828120053757395245602656,20203696714369596246749858442811235,112906711133446840616482313857502608736099880802150,17663899846303076964073697593491385225784399720,2139381647728746745968543930218,2535592580064181927614629779307,2535609513438380717723344639852,1393964741236224397057567637985707361965934,170161873994442464408766289841082013552,3050424501049698372592063321970,93547390322082746882772384939388048634171560499067,309522350085040771729627005,1911606725720009005243801573260,2535602259293131206179828701070,11419359156216626409143895320811800381013235610,276871759909884336914470814,301050276284162521898817439,20771099034817301741455583392143264,2535607095586705494845100038049,11419370059878419647169246911326380557990827944,11419370059878419647169246911326380557990827946,77050189739,11419359162200748865446843747313109631081224109,279811905220486822755186775288039217071,2535573237251068093545686472627,309522350535453511024809908,93544713911407777548750474023714618337865238943681,20771713137706170212343157909526480,6277679483068732554074899783856150407537603464169083213787,51428270755453713103103438992746990705243574010995314298034162,1388511583302109808851960684470811514640373,93547479525077501712363221831936240067319886616571,6277679483068732554074899783856150397945242502644587927551]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 5982493495648648923748035398606720685874950894543279073901796793752774547012586264284243654533787050425219992941211040568901868792677978408869589573242233203318901763323443263132900146330711830702327895212855082848031042418496916756580459586738926358639356982414423298477832032026887581662921103345230722934079464351333959532398014434910396568337949967375286373186031209148542431772844876880771737891108749158596474121487555928209513555165184183368356078503025113598013143743687918173808811173912976738292516590616198772710264337456335464872467194810572542428615915804131105788669569785835971153913550740885643710692514762016067700108490805082983864664816873344256294842374352703643104923235875017462397257987596318510318861368785345179032824790162114366274143408563990013002468615295514179731865534685091440369567088888812197144595601410269569381239245858850730620078209328094650501952268244909035284138967270643059939417383168913866618725466529243406431407608507719697778491888759084843369305591556274144745467898734912689674637077010593138914098715652578326885640269778274926709851767863995786795781270542701999759811410723252851433755021956128519385872468946375860689509904456219025576589748740834223888004226420122103545810749525753409047980884509457606998745160553655851741886975637008699636671202005968193125106866661718403775799882419189509470823104481729935745944169354735585869820270350976296732907215260691917752512925199598149928434116797994769240131501419166973875563977132428079370440358921020918297300438444723572345870828842888515569205659349948729421033251796661786378418259657007646906239350887012622361309145540778986770319582166796191518218091259203912696077938343145659235077659868871658774118834366430530352761588425888818888050072322326925849162777821534178220987467174330692678094307778669050607733721014798500677330694560824627135873886193754594367364427602759783493367167033645129408908977599654765130605913263884735646869288591033674461937308160453025369796776320664293581219456201722589014488752813846535725004880070641859485136016034690919377715277480499548991238270163998282442573940749839605631875134375098873171515500774565691399892499103036794294497646842657989325828177251973437219429836820843426377123048516694630353814336440611423360055854192293383493517210557359582059717592225673021833694389095808967662810204639513365295481342405004967400994914971253385925137284659742543551795838243187274681474814732380143966410304837366830866723485387798097732149346568193382437689724665905421545728125277036016894976120593960859004087342864331344795398428350473412494004115605661052678238628436291432803091997787432604546822736584306292158914519149740659317749193469819263864181324330244151247378231399551784356145340933256740142916105014188774201160951470423068341588442260873795961369928075508650914230441742064455155896511978325352020497189984001538516831005762673626241127372216617589529254716281111451623172972019052251269310202372480479035826507759803560901993285798863332745188761029685731379307456712120491491957613917560565954277367270809914751423575473997069665042155173779939078035662259664349591773467134983615520009596742642983168552585910924514632658688615056435009179762498830765648158082244104740116228064896776420758387591416733943012170533881828531817248927635644928684654168339283655365116375585604846271128917192653111671666541646397130819271361219942989783836254648003001551439228)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2535609505025620492630135150729,3723878398533368230394339825803,309522350535468914121021581,20040902579736923990031048924272785,309522350535444721643165842,309522350535468915193944211,1393966071762423160502168763482260222449820,2535534551182082523448321284274,2535602259293131190792571590835,22067737067318341706502417332705495,11419370061872261640846620720682091148411345156,11419321047916548414346292160530548149333203267,1393962082698994216234440722962855403395398,93544713900517412335747130983883007437333405735270,7061745375082158439,11419337390112333448800731002851866957381048684,3050406366572054293003138373998,229721881895328937474759025,231605493601892367430766941187154933041377665611134466584128475013451077523827,28558900518836120726630940724337013,1393964741236155062741009440570903918942583,3367314186239072009213235206520,2693850619857224027070871640442,30587141479201287769025665852938619,186099789826681371665669014852393802108,307093872184388361979369854,3050406367162404153156858845567,301050571432061099081243008,11374757671139884590810273341220414393122593160,85080409377227021309897257387905948046,29856974723800339592247008747100560,3050406367162458202950262364562,85080409446566170472139975737039690145,3723878398533872686337485445539,2535609513881102575481635445156,20771713134084115552327678215264677,11419359169512233009026540421553133140974508454,309522645737417289002293671,93546988837893101090634492620347037349485574298026,3109815400085126236027799542187,3109815400085126236027799640492,3050387024349236269293706844590,37340732028266162756015,11419370059878419647169246025864597844864735664,275668145167014355499391409,29856974723799454220597860818655667,34683914569881133914548,468279051928487418082532183566573312809399,3050356800613450073412544403896,19148912316906225125729595191335355,295010370147117773816502717,127326466636040315113876423244388785385569551860078920526969154658442743214273723577342426,35445518505226789173772000868450691403577003547123,25070177490018751505058565048179188,75109576449610175839352382375251352053,10615213435128979233159788222113643789941063368533138391390519147155207415433731691022187907013594864143162345975426563235668793162749318455321893375]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1151285486369902962616613079021306158677089011266984871823752418951750032740255909025096592355076777703540733198525258602719674322605534342179780263695877842821139151566935499869482114522183192948741860746823069090790549577494192444399495895139709187186912200367953002619913841471283437421275898592055029058813648006383039125520796117477907994052885703080975064466973115947895346740689739711929100172187144240044537440935714183543730823690426896746878868457415560051109734843395045491469087019830291673532667530065144435300812508170013615435559460025320690172103769086672011792723711300767607292050621973016414930205923446152977755514291879697251286441697790032696999321141484184251558220600134452461109836598192356785221179989223101762340251091691024023838162978069996988612425351539604479641292902972374241064595955740647195574483027896073519773680487308470415345820101921071384840376675957628565089355123785789896903232693082067026946447403578624428209452654898895083691580340748699663493028273331320847690194333560218700942248991761440144122640323577791037724670829580125518157254315799336500070770520200798500634417416752012476634976556021723503012761729330730955480662270266168258150129197634233560888255946740480439217644117405505769416547119188502245516256794891159720814482878893124917798292809448896000403067693412942428185573640043854949950108079566770542192242986491288016731543697293286919002934658605489344867306506529435168110121580554393193309845581330257726991459887251738297830754999674806422822096189664587833789415279154271606906081223642856777374725565561773999701277674504714355386659647201849451323007952598451942220672560334160286834370609412399627863246646155728758413091620516061433611783128795514991423957186789264663474117583281774999712933460863212547889711948649231174709258627233243107231311456078616942905132111088302921031163859220837280238220500771558489584964986817020516542642711300688482431373257058195960790009033771335987948084977095232841589831251849582617440395334717474926333305764644908317015174063770751702269826696333388568691687512988932919357785632091916498158501475925664609445951552716455511266042202722985030955251600932528126823732930904545229501964898538927425446271120841728797238189666986152957955990548834084486880359694300115975625441026346543871609878491737109164163571266894541409372227375985557931617944690889659544197586316415507826164211444163647984141658439768156964966335663919721732443671531995967908093847226140192508370983486778969138003899807592410893181465339460423979422668561660149153175629849097701893279905022077865942579266503956163701174661887325013482768647440032078996420639848819251116630582681977464984306227899564290927699338189820614016172223262331537205863262007517560769885713644599739588790147265404000039289656670657798918769702742964353327892071862275834592123531324354640740819229092325194448706644235904299509281439052462203366990414124268569519031273352777484561945173316290364293327233600791441008362545133)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [4209143639198070324807473797647,35445518505214826040650586441119152659823193791018,93547390251309998361075692367569664907401175702060,170161792894500102601918547407522437678,1393964742372098755983946879979948592601647,4326807392415580442644604932015916781889428016,3723878398533530359980925164081,23204007592449162097017086804531762,3525783811222792113366019250739,6277844125980377767710725806087951356200380171928043723321,85080409377227021162323304798229535290,30505942506474107692912768907483707,3451291181373438413775582952933088706791812338545854376309111753972323,93547390251309998685673474188510656028150740228789,3451289536270591083705634512627662940353575441770536116635037195999986,233349692191672781339007763,2436499347153718307328715692987,231612120087272554279195144549514770664634793702091871682255010957530988714954,8544987157869528653124786729672073299615645316587867188620416728810329471738173664334918972251126,127330231038771996693655512903299037120632479810592016431559618680791245488979336741428223]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 35514529497822393230969900793141069650981856915329456233821578997012582497494526078669207341494168177154367887283082884107495204669329570510848725148412533083920808323596753287918061832536378731999041390060448891060513614224495348834260512568043809435564429057642061108224188106080384868948015985246532580898932634194683607967204594679542797605576559158978368713316898204302896406065772476406097468849850442117872938151558774010539354593811090937561245307625763227924436925207277347882652812892667371008778939482446965531761236857552104956965292232388597797103893875901402171659737767139966181080152054624361418221726487142814181554732726780114276296354376884501829329645428979796713664262471498199954604849275594719914092947954655112434579507224791110586126594716639653721477487251406600419794672553887673989827356806677794143379946488285585087145130329784965653895977210908726652324958374794954477890954377418275512381784619938117705677893563088394116623630064741500174696005300617562379851305736920365509457569892654768458701030493835680949451094610998572744741697510951704620326402098662111037390590216056071936850434023032549852944855185295762917777163457936699601797986339091498538839824523342071629287383557592330514047652339498379617748757339580021240443433929482737836898749127237757783517812138609590143759608813018242813331253921109177700859460765921928395804485902867392176519849109646524296055527675611731424632445414097039587276933676066514075456500590082953114943954518031989131365329291300505938135707999635193635147653681766871401572673612277414826022290000336161136147578084864315279245323719578437369508387177120560165268755357552688225651847217491351986234832269000590883728880075160365314689738169738784330383919612489416874416250650716494404883941343801891072863781093051636783594577055719437896787672312447790617053998718635183968644285506689503496632623466623924495324268048751570892334139591884071489343219625303482510781117321789674217539648106940254787163163076105518604151111174742202961743141203767716504532803563035519893173207716587736233390565410391374364957668156520051881882521405631610907605969502277067233847560350834655695306667203634751851311421473282785046153300562362053975432253278161135961417054962234210493844360935790995592216891884863237693398976799709344048302108715301791328773231548959854852497340564466573472144303437375615982226536006412461162133142706451028069198021867868887045101386752876396211939998647743746322081489977462056273127722170926876654693335158799189305588595944365403817943216867908178316403359120715646512582524436197562539400324977434772880076721365749158061363959941870102215974182052228953340482062050476122570859845945782692573482144463893412596860529833941163978773501225145257056045967344830094481225210931877815485756875096622401803041139086203275943622810237533269143339652)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [170161549307493896624794143892810177777,2822606057120726298712267988210,2436495720228649482054496197909,231605493601892367430766941187154933128495268941903271389003286210990334680342,646734717777559273623985843100149354003179480315813777775200967959,640152699548274449455365966369919951983327125296578587319751056664,646734717777559273623985843100149354003258068759112906773145492761,673062790694698570298465350021066962082903254165951055588778712346,209388625310091958612444475838285182045099996269511912902612288967260649662105812570676508,231605493601892367430766941187154933150275998880874516963662200869540832877853,231605493601892367430766941187154933150283975222503967373776840903127996767518,651671231449522891750450750647821405617249940208657873502812937503,231605493601892367430766941187154933128494604733613029603719456857414332194080,1450496941616790133738247206570721639331431425130675781710502217804377064621925053724675415329,2934918790371606928806633375271328399542350719866954423675318797282253424634535202,295009779797226828402892068,295006385145924310243319086,11419255687114780963694564724673861083579555119,299840317266700586930937137,24015492194255641885658020816919879,305886717522460378378935640,411048357058066157857316186,3367337155829698736953710189916,51428221664692303143406279868906738182810208379227145530940812,61151384419650298246720495578549460366,10385792160306032856728919042071952,30505942512520507732433790361705873,5174273821584839267129660755574919706605919635,307100217071630415029640603,297429254335577019732663708,31732093114755835895197,10385792160306032874743317551553951,23041778053986333115929757148323234,64474454409112587928980013229250780581,2535609513881012426525422099878,1393964742534377855569824464446104259272104,309522645737393088470425001,1393966072005891251923364663867464780553643,513810151120622790387408300,27156904261108635737518,309522350427382523064327600,309522645611279106643566001,304685908918637765190000050,93547479519631654614088041470334988557776313261495,2535573241531253187990619430328,304677791504665360061701561,11419266600079060554060183743467652182035078586,75109576449606548619117637523169549755,28558900518838481963915570269691325,31436566948994058132928,2535602251470738818253036756418,24096770396362970170094374273719748,29856974723800044570495393638948293,2535609513438434760912161185222,615299647443525319996192575471843457670604,170161873984536521077179195011459128785,3451292827681955155673598811460741193267072293122681852367287435959764,1043089252366004066516258949888126781941282556577315539547287267078171424188034650949743975929,28272950307354759205755266111668692741679503373771609356387397472032169471]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 8315013911545850246487081854388237881120376114003279351912545157596825241204659351040771004339306092013456758915787217031649197801188754487327726993325313033667938663455777328750953486155501320168357026701584671822179378080236034719736061936296691499659843902094306139308550677211018096645405578776220050934564106275551998679384608565332854965772914104193860112541049560793938538777048692400932796778880897314246805254067179824658604868663879263586939619990898292137022740945792865772488787821721301504324114445659114739268926069798661799331800139531033644479299189599892085391807076803456542921738063152378764728672672489605266100055116893566384749759721805007720760643753642886582140741709427950298068793202080964260185699228254439212366663488223455413712446646327933404942593638076617241912647159547711109490248133882904868185219743847794681608450364282961653700619515084381816867749430988266596323711827343762095831055390899314627744687850709239279364756549246401424039100241972847960817495237398820613807049969203458854687791649637911718977925821365250264986831738763888655529750210589661184559663919378620916459017832533179903789746436932122820109633298775476478348229618979171052079443799464230842418274031478946187241729011712952417284172801672813486059546670882602886408516469718478015554628220539810357706081680158233071964585876496033602595986093018300668254872243300162872377132419682790138361532545593125981484618631689048393015415771020857713657363579797796282072586876054154847567679836629430780702817934047003435977922850784726185639618810543707837680194336314163752667605754151501538308633518197534216550753726329205178535046728111503248910765410975599195404765050347814409050955021909500933184778426021213848015786375813172651649834598496137556361989435754890922653025392853421346239794599656544953006854244421600948793352614155021206757439401672334059139978784452609663026659239807421451387212151046559769573691620972535106677168383681571829539056151372207942215621596655840359652451570033140601545136474458005296504044432997800767505408181625812209219012509733991029537229317987405024355426246188634645182108076413381049020246973395800039258444505946762621226427998594853579243588747524156002269025458257378282871434750332918662150387957392824138659061734427085993314338146694264909421325756754601177182263044111000287954712946104077925462677167482947772988578167093275627881491221731040085943508274257917798391886001455914238224698975271304573319689129308929776106935143557578277945810893386446594388224600470154934619443505887924512216985764477932471197999760777246498117186797082112369237456930655722941798082308410898862026344636724499732454786378003455663499723198919580429079811155776662368478115649104323199235588508048551914909448255162308140695259948319330481128518813888372878329005684414313316001539366054712153823602740016686626348085103090648148195434633757002985883073322191722498219796008558616866729416595947918694798892274208140689013065775004763847232535929319978976308)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [392915059933536515078495858,22717170333583424789534391629160051,36601583168238294179461,93544713911404452531421889470036623945178896342666,1604554069186609504696944336523,304675872592813961407405709,170161873984513551486498430672793706141,170161873895381868657951050880056762023,270825949643542771864477353,3525793483219698919139366248109,75109576449610175839352366977792908974,36749301304219057397425,36749301304219057397426,2307781390870665064049204207298,301050276284162521898294979,2228535091960331296396007841476,309521760167611957566512837,275662536672268804435386054,275657519067782373536702151,257528356446190115055902413,297423793973223808626892494,162183666145628870042725544627421126355,20446778552776890976761374972976853,37783526016212301487831,20771713132870466843797249593384668,2535602251470738833652104240861,6277790238951500422444292565383654027951960582215071375073,93546855033417257203232485104320643388398434459363,233350430385732287898361575,11419255694426346444889017800829517220619951848,51428221571904487192541915397991195523318832027311300242480873,51428221679658079909674725751312470869824946500503894771015402,51428221643740215670630455633538712420989575009439696594837227,51428221661699147790152590692425591645407260754971795682926316,51427804697197680465462187186897883723620279338787088148373229,309522350517430324744298222,309522645737428272843038448,28485069849815329578737,2535602256193159359715667910386,372356974671531139325009651,499298908349729660140625652,1393953442392463446540549773372515866844917,20771713132877993295538694637166326,309513494891216874286915319,2812717047605735539791866273528,2931588309728621241824291495674,11419310156886721759817429833360967269342977787,1393966072005891251924250125650177906646780,3723869934872273547237672099581,1881891329073755308344841182974,10385792179652536075982462998847231,10385792165142178875053005404937984,32209664899880449968965264942964485,10385792168770284481455795869622022,28272154980699751883638542625385123662277547071671687815445370485040357127,22798626846204369433636498041347848,85080409446521439331226377345578442505,85080409535653122159773757137777598218,71786750255154611560057517348058439435,1393962081968589779969775624883709890109196,170161387077944558628470817940580540175,11419255703731834940475048110976997503562358545,9817854989305323991041999526207251,64474454399206649762949675171860750101,1393962083591657961968725964155205095202585,1911606724539273262742586662684,33507749008363507558419750500343581,10884026937243897532069148304969246812118621989,11419255694426346514239049509346321646317674280,2535602256193159370712932130606,170161873984474865122382932413874380601,170161873865671311404612868610973441855,170160656940916641813676322804522229568,3525783811222792113367361429313,1388478348545356890344069800844368102596425,301051014171944261736046411,307093724232047617803329356,1611696932590009467943383403066065230012237,1393924860663941775732541809719744615358286,30586943388243852785925835039842147,309522350535431527503634321,309522350427358332196888485,766340587072420629867661965618929148092122424795504551,421298986486509786858479550378205975207832544014490702555057659893,3109852884902137712962876284918,1393964076865625319734036396150087051255799,2535602251470612717463739015160,309522645665322302977318906,20771683422313361097544576442179579,167502930660471362769630946301405175806,11240359673054124293687552299214224423589289983]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 15569150698359710025506048323967893145044059790245743698177545407977055347494352513304000996763111888810442993806529293529653481506430150151011720393256989344326368054179974963984717083870633578356350295104962412912465587814789224198352970850824515353096687613771932282539890491644322374903365373665866246078073649054398831017671996793352343667299585873709312850246317825024327303381652147307180392924864828258395618119940379321814084133569223546329679081956200349220848800722799862088111001857600880189926700071776742126049970972451623407733451594340782694827053683428271909351214383440620826469158374285816649077926212448265488521930270376347014796118850366169838989338552482770220514089679223942542220747967426789190833023348131929771751947707045090622173961953166918322901781043111620074853978923535833326509819404058164085136274793852412837954445301189848790179612094395697954216996739861470603927058083191345935213524240526014043563343651191002949030404875738705478010260618917610145798837586926931257538840427992133272271766685134570886140012630903982600570138302320220994347426078908678210200040260515642526610480959262807979317563841685563525001598104692854925639374163672791144458320558623106822483932598102488279214935020660826283058899387034625643654174130649145130081909346613069673576943381804668763911734131815991113028239551508789810898033852669232381493613041126554294527224735668091980479315537354914544192221801007929230698939894527386863078299043664617708098296812693802164324478760270057968467647639181927638341547256538044310771026772737252250363326649882342037536660964141447866520538706125203730621215932499382964417660873733704991108771481539589554135040067660729913076678513527300533186886044932102086391374967104965487532216422458544739573072902835857937624042305386138064702445029669586701006108531127027773000307849908225431536982765108972813536404521141214111836127977273899185656892230076344374465041584096851322085135821039434019036369022611137784225395025257586056297388756088438786254555632743472809951741591868635451634690743524711118119782809334039680336736612134187108229084989921079818708741846823411405837514105992904651042183422084774289923708003405595571663208505645533135951224514242563000191726933672084053258107855500850222834155032650184750698821981195503033350424616175980404271642359978038257194476726309093892649091100458307783121425539763257661724436880167908996332096984685564234875137399101440910458904725564913850883309994527629255021948117302855212749363715915851783417121211532609150637655782050298248846673650818919789938082625768193831816267051264302206672827911425852383988909163776706967686068889734920648902835971670288031282556971414420790635790134694252811849212667099068459711512518365701141732408251885707434467940185225505503619272301906027269159840526713057151988805427944552626226280954566789948827974369338138332797921888086729583354216642947057843141754426181983451642605166736453895876521920877131966395946032689888142087031603798900373412913187520999509384999692695860038528328154580469933822447114814576307228904430461073245420150593460496832758656113943027642633447902576656385185575354885197016767854448023907447184930583497953802007339250299757399214455634449611510569896240)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [64474454409112587928980013229250322448,229721881895267338248495121,3451289529842078773914896412537100362765188895460023335479607720583217,2535602251470612728458585776197,20771653687570064753200886695534672,6277679483068732554074903029368541848541534256816171425873,85080409486188720408187519901994623060,22717259503954093552173531802116182,3723878398533872721526152503387,1393962083753798396554167931040392789565533,307100955878227854523048031,180784176036588914836150370941794525281,276871759909884330202275939,304684285605361614123311211,1990845768713845480738013847660,307103759260823715799408753,276875449258699078823485554,28272990826259581284938365413592561754935313721012643167828560725360418971,24339961226686310358480019850043551,70455412472758985807693058785398694050,162184396411408589521477348556355543203,309521760131525973862293669,1393962083591539081038000156327004893814950,94231503018,299841055262329005497688236,162184964408033362116064822512645709997,1393962083591568791598943005453602472796337,170161792607284714713038442383359811765,28559841361732000181847616044048582,24340010752750362258767647353643208,81756933848534357692519516704634183884,15416473547005324375427447540621519,1897312203586702273992842782205173211653371800934088122239191970975584869700214993,2525695110135119783458046681299,24340010752750362510993420037791956,20771713134079392663414082087657688,170161873984474864532087157241419866336,1393962082942521824289303061190463461466340,165507384894864844945265952432606912743,2535592580064181918811824890088,307103759765284067192119531,1393962082698994216233407254868781617324278,309522645683363088960823555,309522350157131355680284932,23041778061239888141703923252994310,170161874024088945641483228468768186638,307093723763662261440520463,766338394240063563332630827775368005415051147834499429,304671740017731695132582253,11419370061871530969017726159486909035826848115,51427902776912295882349118797307435388557875759558975072149966,170156843293223335866220325155512000975,37634672962157171810769,204721233600967797869737707069376471507,61149518437970387446862592061469237716,51426750325299057082954377045464020088248987701932986534371805,51428197016056142133009923599936648247921130557470434323767777,421299992171542164481046562426475940895326734942603896600491500022,127330109599728723145728125569276550014654860094205898533864589719939624525189178369974777,573443833845980994235057147223661368396541447521876878004238812125009607963297999134643622941829940322815]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 4185171351449112794626634905439580213124703849369377105305204427138115575982173978036317213700286191799362543705932866465660845402974203405680006867228710073200364801130351675590543142410214702154628830547734842869527047130555080480107344812296972958297458086010830347433982958895823712354794522766591491558751923826678480924335719245470240682752205083230894237590019620679173640455554420768949819978115466439008612347780083941993029955888599902390398341147359379648968085576319910667970099692868915532752242738408338164262056325782406132177086881477929576897810857680927176803727104743975115543333579048076814956958473171857458712736431136005895603855128488285666252454100350949282810127356189066316308722283695762491669953427301644491040205959836686897577736034356014374777987874202839603721006620371216285944611030916173835998327316496452307299690131334499091985899405130928228338534536862485631289897713853141592313088887316283847882564313021429154161857761384235222771077168453042386805010287669349353334589888381626497294316932490815166669757878066910279544205236941244278519279543263855131337842638675807144688845101002389096394506989216523951596057092610654526331624929497016654437770285703742700017906132240481484461110134865129938581432352432711811896726344347799542467163014250448663243409104667886979863532870857978733676120913591599763019284307070217093784539196132811762696241877923142808933235656514508723054696689639599182493103291743205819673324236443865155214824981084878103282485036661191161572004050734607965908746730142525024153298883123800329594598177348413720516048656322582371579845031418623467585522583511200276154078744069004153651149450706059334061926027286088417945978699643507177896402891685929712329115307772572627130199716860948161008514630317165097140717867458998716321604947833483223787519400883876021002090013569410707725852162310260292993679754252947734831090186543676467428449745138832723755174347726455422053487636740129096357607606479915805670690347051928878682814947602889632319296592149667002613395801589388255944600749687157336053737973444642529261996363004584831528531647009705561312124566612693497498607780961020351255522486718695808618076550567813905298781138711167245894366665856303672284741613512091214284759045947505452681867110526053672611072670179745770097466219374920292996604579105947684415091587875482901658777590251927879795818611277159880769329290123953138678779188513297336170229128988757307429676462487602424831829064248823210799462526637457958660995776790647662774626065004958135958922144678378538224402807585692472238941569490473446160642087616011467488930250757012661590648706169201873098703308755296481086352927328877414766023767309245123043824617418604336855513826390502270753402083936528573131724675935464344940358853182144768737543712070273748748748037358116326071379022699168156566802450712155363950713138866251594274328436268949787696112609903087973714099454058877360234287975175668296401379868200447633745823175307020672389227879712752675969666287210543105639015339424531855293207924874959482282167807602240476521393846950655454609996955500526437338061261725794262)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [6277679483068732554071579229182586998386355724883344663079,180782877922809766273437100696511193643,77104392404992857814493172601720218156,309522350535479910310224429,4558181610442859055,5174099594354032917807671943572576848312836657,24340010715273661994849125444526643,25070088303933818263084100803043892,75109576449606548619117630926098932280,1393964741804220994012913839189759916384826,28272990844369573378074893831401509295608645454836641902770944189605519931,3723878398533872699523302990396,3486185447329408450459689591357,23041728506160583048569716004266558,93547390327539896232956552925213566859041695474241,304676757531987799513670210,1328614575402259205255085142789941920670275,24339961226686310160317237124538948,24340010744287881575528233358893638,170160981320802880477821166983538057802,297423793991242609478181451,3723878398533656513543022617179,34806823519656714672423369440141919,658855789679516027588915246785390812209762,3723878398533818643129607955043,31731822944967077962343,379619974628471217819820648,51428270575842103695675133441874117157860666369958788857766712,1393964076622196794038688336955579643601722,3525789855851890149130914538300,29856974723799454148540266781778750,197400175209253154515704488907918058308,30507200271689974968737587741827909,85080409535653122159773757138315387718,2476177509301538271429877998408,28558900509164714061609924083753802,598938176717083698697919056325898242925388,421287938664849875623562251311921191307862758057750498334745731920,5397422862939907787224068996826414734591533909,308304569089632041884656470,309522645737386494085800791,2139393737577238715814478750552,1393929513367644543281435897150797797860189,279289906697023172663288671,309521760167556972321350509,309518217960358054099690352,11419370059876877995880946336563605346535285618,1393956100523738388681543802483130968056693,170161873895381868657933032083500770223,9219876341950002712525980674395161955936046458482236531639,37783417923224175551417,80427868191254431186042182980697105340,2535573237251032055954453537726,309522350283232149005575103,279290349400862145136534465,22068053988432650496690255896716227,2535573241236033216411203052484,276872497725597485986128839,766329988509155632093893221813541360525609679789007816,11419370061872261640846619835220343619657343948,1355848463355920025909220346250006740280277,170161386652035149590670116157963314136,15543226236021351841886690025873487713307447562439047046375724169851959756604247417836,1792745134116903245682562180078,51428270755433251857162463336840135235871047244786314863617021,51428270746473152879824979319408042983012361655401276208260095]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 127513438614258385701611465094044695165472580470491102758982198719154092909660514060288636745911924868535644032863144563190879446048237053479253406022404391274711594667637945043741909814121711753144297573117900671798493675081878315215567241457151448625079193739719977810684026492808375835891328906660013057534358039772640355510781552689188959246795469666591643006952468195812871483922380368048144692890601538695929402762463483816259745060157859494163964332619467700121811648148157306609248279162487959305018827937599404942815261187121014081593552824397938173321230372471856474707408775389057557560619312821515477303674938145343621021948340150331392605069274659957648026152014228299662606435049024129142858567702732180922482604334013536470618431989697935945330345317746692487285293515285216791740678777999906123268798944254997154702136333076558400639280968277267546894870541481212676181568541636139696641269792059953839494364641517671693147291309166384749823934643204136206286720954480042000314339116539330417476115384626507642666816878087958241455084467661946982561199033299706160034270631102520117399874371766893109186082349506950456570724426048378594497404899561774974576895599999011873635254359338242518061972932533026542312789794933920414508156463082149616299683082592376654587836069252595950090047183187462124314132467112420129838600390313823969418839556799250500807517219014466706572371917489863802070911391143022406591692134941548793128584986739027775681201999803745227372873270466744247020670260158541605367652241127840773938443013983848197780466505812760065247614067481795863842268146311504600405229407636300539418310360243601596598561937523642582012438960968390694297075892336691023973094803695782626996884945808526698174017752626609087016806546203709682718646767995470524672819329231854636682371826482829347788140206047000982790120468506446420457353294534874662305609946258570458024921462899875470433123880729555561086712489709199096050520731317840008433853231113665176059429143776524605902025656049081004679621537368302109055665046782526541251924068720064445743105172244514691996499471852512773055045282538838050983323223769356669052114653088800269892022814888401099218683485285127069176516404751757648956769889606765905669872284442869391235275504116290455436909708535406589909569153022861939575908523306652030425555121545173757723184173600339492149091820921198781090855919618796991620810965904253182026247574147027194884687160043841372776781962871006923595138169278748337571161096106984156705070048422089140245211599201906179386558517301784729335754753876927933323410542232804503296779953868647779436045558586092976479054315205298911259593213670506844067783139444702966943063615046536570154629082231981453241782329934979693950843168021209936617806677892889211837094257933599873569230120179426988408575901568272936574333010151079992498361873591870174418454100283648133835133769733149088801640586281420005151089096828001352851374339051424532211536153948035397772640921247513817177015047728553133035615178099976053981974427624940579763170766894361190961073628367334470958202101341014724324)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [16772011610451488073078474793501454906436494382,309522645737434871252821040,309521760077513567076328515,295012731564574960190137413,3723869934872201469844639753286,205376111140952779758549567686084011085,2535592580064181927607917913166,19960000754931576289883107172820050,20771713137714434443760159718057051,6277679483068732554074238415340902561592298572517649327219,11419370061871369016753653761594651085975266425,34156647478486546852604745595626618,28272963787327690997554180618277756232366678009990398798964311367548314892,17243261658828939994909829842082067681906096433050587017896812680973294054024380196117,2693854246192123169167184012569,51428221643740215670630455633132945350404700269800190450246938,6277679483068732554071579229182586998386355696296042341712,766318296273038641854440794127998501667672066103682395,2535609513289851920640214312285,11419359156881240407036345582571415548729992563,51428221664692303143406279868500971112225333639587639386350964,51428221535984795987231657333245396629595344896274464651519350,51426750325299057082954375049187850050301610663055180423931310,51426750325299057082997939169955613846226947715637997049128397,85080409535713575534448354480558089678,80808814031,372367009952535209028396497,3644650236019554265955524978132,1043089249026656506697915913555963800734188172698834372343956279635012163636148891906547852774,231612340835238516552639766574372446492389642654932407283628851104685482747383,28272963787327690923985396554635984477684303729459615400833244719527536127]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1691456300034530817430785605697258524142912872130246460310509547896141199635636400484782416969506034246586226537837182200608461761422679388161379945560101835052600606673464191912816258156262021308085685319721465739305722804207837063019851219441322017132139289404321073144518620520858016573524836377381822849052528313092359388388250048387625104810223343391566720657602802673569263529997606099627567287474165540074084981906967041064520897664074872423561708226018077360559602968187447521805287146814639212638604173682774610338896689319266951207764446991038412325242131253012797570315706163449958561769463782365815348940920750862045114885541202950640429312120256916236217875361382977582500160598210589775233224056763127834663944946131880127338179724933473328539967207122221292306897973412753535432506562788147722602263914571878780988257543400385361901165404236673667244524189299522442539994552236011334024078145170034787231645637302260372293300416403952197605720072353120214514548041164535937132607276517535058939416891118645855411136776320433480066444489580776372602691793648696058361519539336602788642295077945014022433834253415797091618466378357137791632851302578740451024308742849677078783438939568143900132395563244933860500128411089170774054363532006841558782503364033656437246029756249149176373485847594598317554847740848048526781041660773379206248426786512438427966435378471238542285840710551096561551671213071606561645555925314048568555176096647545441962981322614677753200973850365067485446030167008305408819820181478468849216098246472505231237929856282784278940945491892622058889468143508034524874798826384375102439768514854252386363292602603897523361674908503353538166577267023725778868745891581305970915133200639869820380190356203457812553638206266305080879571189497218392813279972387919260864909721423153415811504828552783599829160088847933714224420937309717169603137984740062497534269051017057622779286500796389287123638838051378621819475573859389737706986624800715960138851645541350086523853506303976764289088581346269465365633424106875899534386916034107715827043188012507461478508613043358066405398801652760620249792568190661453333495415392782095955397508879878646732120130189869546489966353418879722116621749900959363818205839388022149904896612831455882949701326502630918949777439063282672277235159940436306202617301419539223599667812696085133129209734244911507138399965073400057844120890648418265256809006559705358747381939278331418920320498010497703598368212022254968198037074838102555499656042163097421638945365970013677991649034185323765537098911604918687380672894871455856074356228818899841854612790326749780246717530048942528379039991821599220544470905319526222978320312723307400144807780256236403700873220534200545863484600938267779392868211450166256950401901167449460925640867331505312738100157529304003886895010636971603974744921203105052181449788047463139423531740832396724225482174752955770073910398896021179899840952)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [290177175950145438522713644,421287938664849875624142125138245654819028801579322388457521587757,3451190793542450181111145501305164442142530423789350176749636927006254,290168320431994189867558447,275659882268902548737271344,217631442927400348351374897,421287938664849875624142125138246222954278671054604229561996453426,51426750325299057083003383687826537030946627448168751572100659,51428221571904487192541915397585428452733957287671794097890868,51428221679658079909674725750906703799240071760864388626425397,51428221661699147790152590692019824574822386015332289538336310,421287938664849875989606737448442436991896106720620725557143709240,646734717777559273623985843120087936308255814771967757061877540413,3451190793944233741015590421489221612253416008810987007405393403881024,33647816052534278268483,51428197180698687242941337511635142994032211048441377907975748,421295170008654671756575149107272730935204610670438493740573042246,35422018535405177448007,51426750325299057127637545845383843253414840412917294498227784,28272734687024206133722121357506823704097541864534944579136938099969271370,51427633057697103485910056368942796281826192871452876324382283,3451289529842078773914896412537097038721346664166156244669670196422221,93547390327539896232956552925213566859037396870735,1355848463355920025909220346241205811979856,1709747439026171532406990828078286173447763,24339485793635942417332294083847765,295009336624980509334480502,93547434841908036529782385687223896172791785793143,51428246055913449841453399707753656438140932842912033044080260,28272154980699751883638553586736666532486659370141468004514498117193836166,231605493601892367430767030982546772234133372340748649510517524993332537632391,671417286137377364256310380858448193882996861759419406269035751048,653316736006844097792605719850317338328186767237450027772201051785,640152699548274449455365966389858534288324880312381388865412179594,666480772465413746129845473310776142368048654162518666678989923979,640152699548274449455365966389858534288324880902749265614248781452,646734717777559273623985843120087936308255824365283585067643217549,231605493601892367430767030982546772277694168496871691217638820194572091434640,25560134925548334791558163555164735625714255020987154864209638307607947491506389591697,28272154980699751883638553586736666532486983928314043391651908586685212306,28272154980699751883638553586736666532486984047173218766107585622458672787,651671231449522891750450750667759987823216122253145900114642904724,28272154980699751883638553586736666532486659360251250449165858906526852758,231605493601892367430767030982546772234130714696152535299888492244840042604185,2934918790371606928806633375271339360893893576784111144170091138677209084482987674,359164673930094212120303021744595325867695491278463592472567163302881230202523,28272154980699751883638553586736666532485361157247326752244480967589373596,28272154980699751883638553586736666532486983621267436948469546909702727325,231605493601892367430767030982546772234122737380799071324624509456009497028254,1531978380670169577188985034156462706207380687634943690665707330505752146251245031322923869856,2495977296375096620244014638753,309522350283243140362938019,309522645737382094697047716,51428246055913449841453399707753656405499640367095149474096805,297424236713100378507421350,3109777922941762106782305396391,162184314865784846490311425783475119788,309522350157142350796564141,2535607095586705468466754135727,2535573237251032053754893412017,3109834742898240070094595467080,421294367005526153192318526205831502856522378956148494685501827041,2535609513880724259922824275943,51427535034854266747109195093485290876040329462420465710442472,75109576449606548619027552336482543593,309513494891214673652787178,1043067864127490885872303326498858501485358358105624925140159140786584117862579816448205268980,3451289528636875240720653705853402880111799635197434715278577182222335]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 467333836776081625904972987241861118921141300964395839301387941619268118640642003963373377294008833420506297447861422663214761864893027399153633318129821469344783393455031693307308259184650158221922080350347833912838518626435970412517888592926149665948207308852040491157943210438097398848193648373411059448816424725631568703383976240105545278726385509891820793053433184672372370440966639377153348215571189440845395049379044239823605302345292479295649003250649347872301545565503579448554633554962032921030598595442942014717902445788034343603328389534930180556772817368759200881148661864398588881330133404606264283167329077879473153561108679756128597734638477052745379338544833002030994315141750618334624437632993093501842968088059931802793345684380009115715253653640717124715843901198792863548161097827685377968891997481124552386421174183817830516348810967330972618921960781257856843640727748065352597719164884900884356855661395113686158051316206301206572320930245738853310440997525372659330016202415070702869552126671491809058430402738319757364705700470427718232114580357723538473570287053504001319566548126580736096978744173401865887870861066659467290881482460900117526197419495929793367862663994739392003082401915354999960911224611343050460729982928919241351581254824261712735092808632753564920178644308504769170425628868174736183077865566212956446628492796820396855132152097351357234965420460505369851345225647501085313326688471026532139890980742036453448531943546505645385650193942479952684731028052593966853159894783437705866058716677131693104039493557306514366184395637568109063998217711938416343807792470682391409750093891488512364411507431802263246166954621971278078565268288412111312372280967907644082086817351920882751626149478841866380601593798374991914269092847591723948997161724741724925704194201272661003695021363734181325275401583445048439419232047880750687584270152339397149791673859635309675683387711387124180540057800690209465794085081702938119679976150547177423234168710426675007011771307508354994947504318070870446389358813583930693041020561888578997137648305756294313160210886035980594897188426275390457817595553249124648144401091118669643661146113534789943552593970394922474340543518006965070780872586205078699302358199362474706084049353211368917892841762479176896765544793890572199659705960334720096914630303294084635624759368569541172022627210626658483188415031777654052358773780025679593437693010859925447192616990643274434166214576270533664723601996464493090477237715941858192619825716928514710686687043103202500247834939479795915556014051397384257851405658013743883636805171519344962145290800945601129638752747310648466810007072841775105715751634061101756637445371163974132227784736237196000011121574899181087187139086004054947370647692476480053826270970783481877252154416720687782598767597875502362299233960250120516229207268692993787297152399320583983338146677397196121057300830258347060766936640122242692737519840768327212387059784964675546655541730595108803164746539350226964484976782196441965282450096258937567949446423371022664983380733669533845480397069265284458205362875063066033948649923781220885933361244836366698182126581354484)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [5397395641680106656200964643503450792307861521,6277736354847410640153878693554148684908555975698047477850,15701118584508093148727283308796911353685092443,421294366539632542261482023172766019463902118613551315619339479132,1328616569487780441114256151419234424531038,276877220668611490638080095,3451291182377872771152067425892702877568769574826329437684845209626860,93547434923585774530695125238880769725043131590894,1393965407391843885390499145380587238271217,3451291182378363277480564193726167207549181023617085236728339584952592,3451291182377872831017001457232465712802148326231165252123643264018777,8544983083796725940516902629370825957831594677081839679989273420480374781389127212719316474145137,295012731564574978445977970,15543233682903404132513005539693141589478848065445341974889344452650615892310070569331,9220510940216683921071290508305798694450446415355091495309,127330109495965436502447024181361723609627583855735000180869843109441557793219375554013591,231612230582607386172405354461900444644428324945066836510512955066235925473697,3451289533458572105895670935396842233037379522822525524484571798612389,11419364617353336072017700464041175234543298983,127330170330356448002411464296767024185643989408451147429671124957331882994651143766714801,75534425616265475239374602171875089009650320369831229677775290,1393965407391695321705157573480136138762685,254550511323341814520028548734865938803735113045589545544107057554641167556895468430035133624069646664336032024538602653461948927]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 38737824255340961948645934258476735983430576763480301870445498932667535606550831312345050999088144572562726410569420897561972467260129223975500098622707373824059314664877232207350348428851758856965146591452417402582610195843641083486268596461013322438693797244874957140127311336960073629529415357049264751945212175929612225544049630103639241776296460411783665161974733439400921049184208785734437399938257105263768393809486182098113829567269987155694636783149603782572843971233503741926158066228139179186903742542672041686025674287389761455683228917812123880294809890155952015337434947267928532019833591727805697929619828481938205272055217302610106110417462621015116515099382795354142537057590629132231011653126678353217783542958043627934335532490490202606153478191134425064537919024282450946189965985516340876772872528865948402788408488834791012957309437769010921704838037046018393769990921656534129620833736170374792617836188617430148358033211339645896194663216298029532376001808542264293710670915260985357450527541795442584371793425827697421064555234318697575483248886619470612968473889547585089772291563027778507232313688331704162988793491107838127224563886767134982181638627949320197922260370595048842227025254452696310236110128727545686875478919315040376559801096887668856776888777825406395998169588075366986372065200602443143522446248701601773362561340461931793081970655042386835711268152838361154501658324914366407055706822392472823001091779806155469217473165254170796976505248502254900202662555346255761598399299999318376500643088882353746464274283229379615918795655260689765437719095082898532877628021792591408392680710485162768690913365527340612850870406861819916472340772596239275985206509892192130628345511617310984341182500745296592641564646162168857388907753358355978942715116773846632190905818059999492012716766890353268268399546944200278456319605266410197945884586737923186509082898832764341057415796212162426410103562962007847422051181744272528674760664643080415031450071227451679627854784626291199717435194453794580285854279403818230532111454754536997165584383984107024855471996741601838616274405147142010561869025915083448656583819771477501910514203145195936950100344201258373676021658482726537576876227171530290124321001814618483186717902901200781148235934241387818394818821381383731974735170828544573043662442724637327411424615026401770012019440027246631600721958536104495639893829659332339955973553255554781490578736621458820647871216684749979761384134566834405565304711207307186588560840727515827288048191776686912991458114975845011425224496137203106542015696484781043993372203518659590382115608911564918225955484126876460616936067486184380672017283725548742805054088070064197506862892615397471289869500456888112638568835168745715374629025584846513673940280396671573537623311063405372991598753074024888382348854927580240939773)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [75110144357079076757814538012160076384,225978576999752747218345779479664437879,51428246235517751740695050744603488394809589325160863392246559,279812878904908067903166835543838960421,28272977366032302397472940219900080602939500649256135391424318479058906035,6277862067372247295099290901708719608708774735576036191157,23618088588586316620669493140224221740293417542565474943161539479939356982261165370297,5040556491922684325423984145753546039837109179,2535602258554342601146195553213,231605493601892367430767030982546772234133371204765345814576115736685274344383,3925393978841785807466319765813920349960055745,37783454024602115386310,20771653702077174588624820403907537,1897312203586702273992843517809023158142020594192809588265694880752820514083220434,19797889998264751588655474400472019,3451274715279258889120861678316554530256041337051103714257222140603348,20771465502551239279057751425100757,20771465502551239279057747667004374,20771465502551239279057755720068055,20771465502551239279057750351358936,20771465502551239279057752498842585,170159845396899752174041172242102627290,170159845396899752174041110669450554331,34093276356190658505692,30256281531265033841629,34093528557769791253470,32322316867520503622623,309522645737445873887751136,31879811257309774588897,34093060229597429738466,37783489987423336541155,309522645737445874961624036,20771713132870466843795050570132453,454573966659204268369423334,379611415068972046080715751,309522350535453520957975528,2971192714266678324347779591145,2812710998254018736017188760554,9168649468946554613820105131863019,10385792173607021534202577307347948,9980015230933755707253020429003757,9168649467737186072363105460235246,24096701071719736882810317157215215,9817854989305323973027599137680368,165507384894864844945265943631678057458,631601295689509834648487966415843242847219,9168609846400750492813478274313207,170161387157182391663848372427726728191]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 4058118065772576006841434039552266553309955830520690776576303381597607499905112717501449197225835261717866173092445014333153015832124917501057192669569544412595076073690030830945070919061896547774926905059646034718890702198972210716030778542883427757884633739834182308392564475868523713397016393603542399345713457550035490162684459652029058437590736122830982645451142105670585514665493103336361467457747706136517725314749034683906253085382886009603098807976262114116057379562309241097581850340062063675476975087666199164745405354396211963559951624368476503638682776379218277063164778554516230692671662971256983807633746222540325211887601481601622585193099266808501540308062286793847217982339626688585441744238927001906452541426984429945712723765711832661302953719964839029255788854338352203868035294168761387363906715764402625059370345144284732092870228186841298993909431443163420054425202363968587524262611206871770019945763123723321418911274182263667263988431134179401267921300052040942548557165110758955734214616198798651230690555497016189502299598946090375982194183553713696294608191455629341102163769611878110891362510562229680496202895380406704491448445752639789725574251010770551513625084896571801755846387501927273171459650613777711462517316024317739614357003762729516454065554395976699082345773389075451489637974107065095965132273699503333028952483515553296463573729848155030382838127081493970814631441538492130456946853186168678963758951559581470060992474969662371993552643251520935440649288600677972118647833670798679644246231453675264946395458562122754318306742395714466506651293604157737258517451378856046182340138927527877722821155172412751958325423016903357504530131503715066735524800608608123751763811720956779794013608993804407622968817030057463609133778392036838742760085894505063669608955434600879432234959515654187850949435170070368998541278805138777643293161049996152016126995260787324178601928197523483709059506613396633515425053134239347934510891535688915818903132145109327136411829176498120463296122284426635027512419174112317701866466179340737090234058123274050602066646892452711124030383051470384126383878018942716274011942359030364820888243312549516401177187151882300363159541872814394932207281153655827661706976999258288094928112493104316189980298472023175040906198928926835300527401725055730025993139703791327219455919810764828290819386167175363245758407382820862391094619226914201814331692941636461874323620055768830894337707710758033711509245822798623193858927477312085192423636091667806644835956005538771965162693454918715265592991946374846220069278883011657789510264847847849743334763861761024523979163604332343754235511623582089936223578945317622028187194831573075741828033978548877980826728273407538934793908574799378103895512230640740718244104442562997022525651843226655886186129412527736645001865219795037054631340594721180386847964567278083286202449739469387089198163174386036272196691675150018553700300863331143437037771831468562470586755384424858546750884076)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [10884048715315380482054882604492439297197517827,21614088738214822616253006556929456859554918115940939180926749721132765390819973508231,5174360963117194438887455758878790776087784607,588077058089870051169119714449497123007649,500936855043853420011245967674161800817826,34387865828215995051174,2535609513289851909644560051367,309521759789248006552530089,7870416797987819178001300456385706,170161386622325797869040726342818671791,2535609513881156548310566120627,51426750325299057083025166412581126939512575880182754903502009,128285918037106216363040850162427178171,51426750325299057082954379039305944448234447340222665911610684,170161874024157855889102917815075908927,231612341010550579521901173461173398616106001316382375403710360560068511837556,170161874024088945641591222490376056203,21156363475812148483773139829761652335832094402665439539624806507441025143582929860818236867808682788539865335476047070539263]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 28926814844391137182799845263540804694446145542375881184514683152514850542477902823259977311989822503426724154449320646513419158135875905784223743584690969804121053330763302253259285109680640007243272758635984838216189192553553471885861134651191560266215751418429336833260055782477033312779626784727180647487802453966191742626836079572370642878553334838627047628876808213134595640605136158791657632363458695678039163410255425690203803204304471933462889505708672093144012423805114360365979442164042314665652462935845145980839510701881972115933192838979327823612421811141990051719909568052348888343230288147644206844943895373996398035176171218773448029140599022355248907954150302686806662895849288811000359904399736025285905695654176873910840242560687335262782734823059555091728232943841485082571818971872091374425110881253736113309564259280037993292549690254275172979424822723154899167502977930093879701885935838627245917129863253885629272352403965827313328045025826594487940950434746423813812060458447598310383613745644236670703213254726309392789301247214708329896256471714840184860477588770911925337262601204298439407574961222699433769003974893288927179641254559812157274424128441696898317329752232743452868204561364476468392269097080352767591763354248278946926751720961225309372518720874462969121388122816861432174432066389395490216368196817395456459917220552016399662642479891343164315532069115904604560344194804532126148605745186590067501864425424694270126287697857766541850884422388326853592198107458975639558170641426180654462419001758385243942940152153742583207033519801940604693906383059199613725737374836207794373131150258995765815917720821016308236008733401794302578178549817616824015013169266245459953875409960019027538953716173605193906333726844454827370372321257596478041972570562922179358964336798476676175719584405992093813924813406197679628588495550738542808217176709789587759768636132683561086195937316526455916841289756229188315873891689271790086844270669708418863886755783941519104262352966957461424403779171096510074850314850202321209006012786413279452260387853745639239392404604944226390530405562035643200873941042809809336583496004941852028003894459207276282153039563095559185993174687783898116563310190586949210071634012884852643321126632416443802270832374999041766148121937614732558106850902078637056862213200515283139606925310570149807980652107818656312809563144969901573057393442810710714720984808013368231117487887753203876926598575970770407657681743712576933602528207601400436847482851379684545752257261767500628548824635521899420890246924777891760721719063375569658521701956031529948337648091850148734004626753031736718800060485139060081174760348503100343395599337568043200880270059547037083632276230393543558818316938329289416075740136345569434371002308535471244697776674179944532389413736168281165220063445913816502303630098304929763979750283625115727996530104518)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [9817805478960702360943495173942826,309522645683327904588476010,51428221535984795987231665309587224108094766015389856873492112,170161387176930189171688992230809022099,51428221535984795987231665309587224108094766015389856873492116,2535609505025620475032042516117,280503998127444381971787416,1524632498217169290331974388503337180475033,18499657307960841639601579058704027,51427657640486404575608914210423371002330929331486795305496222,421295170008654671756575181774380117604598111179502706647387516576,2535607095143641321729660595876,51428123617904954463193597971797460430620021028606484105047718,6277841117842625402947151747297984538090526338797938847400,51428246235504598002940729602232896653022381151877687042551465,51428246055913449841453391066797831034542281769147759931961002,309521759915375186545487533,51427755732175102907147936753475898456563187710831670380637870,3451282950234845111591502742796296284420625473030590297219007454817967,421287938664849875624142125138245654947774565665001937047030509233,6277859095045790350871593628275929586597845349763034558132,51428221535984795987231665974201222000552702467398940129930933,421300393562663481326496743274703794688223234529172726236956241590,3451251684643919731022140607373098917745581144287816953604772952190647,421299992245033111888747699909120968622945096908081649374251101882,3451289535065681885447171069126643213554077139668097953452325012942524,421299991901787040558930116875952740866084186708341463649216278206,309522645683363088961089257,3451190793542450181108222007348766076543850518545047307426763822083838,51426750325299057082954377045464010184728673418855599747903243,421299992073426543693537534341167714763367272527135529731661672207,421299990822787448727401807660656410886021686259478109648728108816,309522645737401885903990639,9817805417297810922429209673674619,1897366487754303126922863639290226003408202362169351612850453166799565256796155903]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 24787154133029772426714671749384325559055504918088533544569527688523626485211256993850175048238342406273576613967009403674591918084501561742907839719661919547898105614305641451697314755100818643007171444924588656563967489659798383695966070685653167590945719781780273139073583371301390400567037949122089833724759176094738534012918088584620345054870687101648229766009107378210301847035585103171870995129633343656831221533484452675649158294001063390575734177076347987821807482073374372787077653401358875844988828719090504798704569027479418350461608042511155253367079425065641483655637803234539344307639397718612282857951297362850314962133471375842709110040376435581329665594725732047539696812129685033544881654186422239587051387963018408399181223258414945247528641993046267569779294841793714638305842697779671169333277636696359651309649210073328907616787193657144567962739385715149232946191944960435862565419017174956592529835970578204688792439657942808634240739419264182612021710098418172870269683087541937855449860838647430687973760756430125457486772671487842784585649902192398944808853923185353292073361533427132880949474340934373020736065588140448561476665037069641252602267655663886182242482436726555633578928548476634332210749941614486102468443453434127262247826164074526918706423667690471499380467172438951387445238152502414648528042043713176197932966897357333491244119020012728189580539647852897366771194745870633091728644364003534734820451019556888534553964976736337461843806400059062322541852887996036107240881970810979249432778950230718195811526092819794742262748935894093045824883066464062130194630123246166758382828998324560033711925776453471898697010209998988309347600738742993103766083128230110265217196175279132174421292735278189492244311652987469827249150480582913553208623350330011313830211753743259026584580753853654231921083044255214018617541113692498356532891885301622732715367081053098211883123582839772730866380665332987036984133938003603543664419972816981410723426441279004983075854430241798759079610449730306505542966758654157032526080406526510997494054864763509567218794433717656152971656521504239325375177295336267302953870381907133010823689452621995660728098129351621759482404822349634051774629492670391830770364044045897171674292226757948675798331774828087096771098531089439795749074710423584461668923140665162326293301544229289127539819561210051232935296183490580262371115477636602730250427060118180207004719881339450091675525761633841234442413438950043591226934717897781034301291393488120252781912899789625973463020077502564640158209233520183353968159221750162137591912288168554024501444117785679768401478856573746049954718437911807344944361391439986683000013847564051082199640655424671248330980811147474057195071342582628323170167538212078055303213457177932334193887355682985631759899725012534592002970132098142113313018553993761592705819589856594150239348965158768132074429448645450406538296464849)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [421296175080628973944984840272141633638037801257649054552557531141,3451282953047354520899252424111317556427849327628523433227710366658567,51428221610815506784839874691840333438972276402991342122086409,3109815400085126236027799711755,3451289536271081590043266022571741357154010480747043894418458532556812,51428221595849730018571428809434600751957538281714592882012174,51428221535984795987231657333245654123542991280005037880520719,421299188261089490795696702825025281730893420774700951800143327249,231605493601892367430767030982546772234130714371663704292991102408670002556952,421299188334685194986873821629069442343478305138962248777115545627,4817527259872215459177427962882503084426276898,421299188261089483487965497827494583953923605724135434385500319779,20771406092311309270814708232826917,9168649468946111891971136759836710,2535573237251068084749324562474,3451282953449260635546712733504674096606422364052267989390894962749485,231605493601892367430767030982546772234130714696152535299445265957523395227695,51428123564032907984948518229620984733073291711824068621545522,51428123564037292489860510938375595787571440560883036419174453,3451282953649956191713575507060965569316317589117843615228586963677241,297423793991242603572080698,421299188261113437500024369669340049106877477071978014254859989051,28272990841075550347266353880288379551605347346648470552727695772336697406,1393966071600005408008213333040747409846337,28272640267967685189879638866156116513129215892228742156954807458073325635,3451266496595489828785727634830917177528543793322561278446685056315462,80425190358527951183482864509378932809,80427868161548708308123130699107315786,6277679483068732554078890713326157020997725800299240534092,631625222361430574600788342190643834662989,51428246055913449841453391066797831034543463531862713355382862,309522350517445710927605843,51427240738838641818362316632103845802675186474237597322227801,17850659869133548515177047356354659,421295170008654671756619794162453145682437672918692576850042859623,13471261718412845546559947063283918494025330794,442692152669729724396769664482976473690396576436351805263579099243,6277679483068732554071578985754057673309178433531963781228,51428221709593652794732620514849987884852279407951359180189805,421299187353765319232264036679610240265106343900849056055829639281,275658404511497911595380850,421299188334577431894083808509154083292204788619047641769587945590,421291956132566153776024097850195191890481449730928897582225600631,2109704938332592719011907383416,421292357867077218523592912557997786811208291330608741865839571065,3451251679621649786593198728211145309759556263514886799903944321446010,231612230528616727905797046696472470418474076165274647223687031183463861366919,3451287890564406374212441575227677393218045549097432211051167557267664,51428270743473784181902027772231336650144736727965418937823451,380875690662090998762222581433724397804055437758403258201213680827167029506276,3451190793542450181112972289116174852288099472149217103189374726484197,2535573241236033216420061425894,286549955661304589926707431,214005550966275606895309032,36602538098514862846185,6277856101158258774904002688670852386689909756538186019050,20203696699860567391509100359102699,170161873746790376841684127880861757677,93547390327539895259361263358024517947293542297838,2495973667679122206547114373359,6277859095045790285534720642245379283530482169716831334640,170160575761755784471884547895636570353,421299791304238751852790571550585627537808641706629397705716052210,3451289536270713764175060029962532765537175569916446778730985835901313,28272990846012064337989043776018131652696906729665934302178434220813103494,421300392557298513474970622366465650412658827771875380707420189130,421300394003989270560020677913020123278506614530184723198246826449,1897368297558174175292926213264940956927496274388980715538648881345708852582986239]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 2525869781005613242270131538741969174070989673263083977554132635104979077422471195931607930498946751284469130579282732541552714538527644767049585158223285048715433216194722708457266706990982984713714634271612975089021816059667140990190956225529079742860539255811877666462009105621339827664582864604900790320597343142542048523017250200958780444054757031450827752003329090844098580775866267033695123958837680420762408501052065052329827029923483938189899263312318048179374084835252937886174157359536238539555004703365149929289205554828732551550642203159811239261832575457657630822369765820365481448828376380298306128973768901205679881353158164323019843208371824719154151570218264826180432518927566260670200855965971801372466319647858966205694019776404827740559920347275674408965163034070835962730053029789146083366318268330341911210910951028565373791186569754863719141013530152874223699142535633363615765216901560105435113541915594602157508602948457474154405882768198452993718861462207536473772555778196363462904415325937191243900265803241017506136464019270994596700783103645233855200518357934567170049004304639696983129144635086556999896418461365473219836180846122300633645819005513042256869496005603958521863957178552850697216422895610481547314354969415358291590644170767066803572806918294290795800346610939764906429113015873126429977144319046400194647582070832664598507148752081996357329801453290168181062327774044386420620221983408238863211948034138751296105330018279422174672699704040063007831458176995223872675572489222285090364387203825715506760742303536172193632661726724329214091835629505098392634529750400487055344537381438342100741696901224095067049020558716623781407113315573734811108168285863500971008075018853032645318975336839668242311096814660925204522549677116385311161855046231030309929739486369938266088458215121680181124804247891946313423395999146638294064770915133668845179197666937416480898444462741133263247826047233779457299765649315741971008246927655953665582666477301404245305834942572372061298692161134795968748059810138860725708747477095373979052358925431797488821193155449814194466944282052538534579203039002941869454203070344587178412488907278917802644566227532797290522259634548322494539297336009617316986138467955520661033719055609891930093402272806917090439232370016310930768763239379133057948611160063060886082173580673849144875874034132397781840672110270976922132423057271944127889703053349458874884294069824137541872088434397473958387200138962000649147235432423223140685889131793345477770720177151595664483850551012673724370544583567887333369710449768509156677359441320402402662094841237657474829418856612010312022741538169361035737753258863350131404681650993879647116866198598196429294191837377231100174033161662771297972249918387769642468161389340590555128707041299012522651855054409499797015768794906096838350453477058960793020715347373064870283161249585060454877216415600760050122155053770531736221508380986588570343588359265534643674125625019342243708399938729892434074128717034323255941940470120986296986173486197198437538559466271178238891065767095829469)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1267796896192209237516976697889,4090267542404383338856537043672,6277865060527600548788467382885003840669182648548963824372,28272249348741413289159524925885803383000724289607934521049793965386019578,51427608537768449631688322635390361876879254971750066689061627,24340010744287881575528233089512194,421299992073447495781010310165403082789129093160505317180597777155,6277847101595481026653409550780210495698846541499679552299,3451282953047280865330492591067528584031078398331203793082174837535534,3451292827882798028985852095421897649942176402234972880574800938840882,51428123564025600253743520698923207763258241146306653978538804,6277862087833493236074947863318885559498363117032048604070,6277862067372247295099290901708719608708774632221943182334,9168718792378057743943612610032639]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 665056928973228693035274770331279388613437737701258516042430243959246136965179838551687442754654644031048952546495377448817632398411587719459764560671442215292383026272310620441677081904749647351108508694283526594016624366014250006771552572878461646372724116444475411639890529312796967731077568898421596611245979568359942505543049965256067484955291268087477272908684697728562213513178416228996812478732101492738521465550868894528523002441325521743740243283668472098797504962065586807194525361785089593304863765760509746739290653995477337482013328014868969577212502537152425586219333150520997502347039291917089458205246787166379087314277951963553298065770321742290161089289033792703043214447697832506610250827394153700519986993508138622258739946864159744942332793690007584293212499596464405858964490321409817576268408751258989384376437922476762992428358648031803598630871615787085088270399790284408146250873711000847854439224648063283328036870629020764914331112703355255511095158914310250629789765817311730816818786697735426905762868968684964960172393062961427280382382922859511816009510843737844539815906049005104437941620308439751511065800409990254185515513687860256382821621009099296163664401711877232814620777556221681863751674017139199684325733860250020125869961910504227687002807777572719041090488229664453138962428742956516440750881484679743513391306792539475054266538323002901343175198589106807768356808132242946743197388497550189083941328638178893880569604454313520626801841785635330291031682012487642127277568532636974596593926340617192532542304840153847115222787696561584400131335541845390067769227936428197081155463187607973007329353546209140988937790459637021407413466237883848027191132103287407081188321487536127427778127229615712021441414361313031205292104266387881383060266662367868575162689374144697832819000776487385574672017019315617466257770392256998523008068825419560223161648753106221827171736378800123329305151344658112630617192569994896110577839015548293801115708491783237926460213375269919836620333201930566913385560134861930512019207730906820791254110671113785910177186222058520202113447663435543458173252452893292656246904788160343682666420765032843360210555685504813121592640491997394103449087073103411887821184236109010520776705160929930026807497834187731405525745893507010368647775820940067384837772613452616894431598719949064813038006547372596284995799822243054564644244788655876931614200123550847792960687895313159840899513959022362922113465036558002142010763472152614989203275744283287198700238310355863529553860002972988441000169655704021029450807359436197975129313487240476197733008449688280837733971496855522409902739074246844725616714408966310642876432011503171354183190197509975260658352420003434167879082386358918870882315504602176156367358491796077293833988048614042285144136017427655339264075341613121071744599877)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [1897358344135608800834630622778143279393109471896285960735945958193113733461357642,46493614582774780122341623710171435278815361054488956090331708434265584715,12549966894450029176332165399809742489250862593105458713895362826407976474182301250482048436843603,37222684198515558790568457725490541654,421299992220546111232157952750860274758742456005685426493489853528,3451202313078785801899356070054417363866435584223848394856938551030873,51428197016056142133009923599692962224649440086066479347184734,6277679483068732554079555327324042225083913818350956754015,421294166408073653860894506146783502693996730294614375201344762988,421294166408064666721728130748997631926491080370466107564825162861,421292759601588283271161798044532863595967440797393588035632673903,28272154983991162806396722847181711339777979634958125898943524187503768690,1897366487975846554487990251260296661885538743148433502495569368651602058229494899,3451223708253715142933635313822880951174525092928420548738017368388724,2535573237251068093545417585785,51428123456270180570344727052307497026017332156550794236048569,9817805463241271838535200971601144,499300237091882475914704123,170160170024417524451752529177610171702,37783490024808343319863,421299188236497717278666927020066972285417973446821674201687962936,31436639010990706177337,421294366539632542261437410793333216747588216349018581079744755002,3451282942802094540995421663544358021580935238425012305846537135502651,1198462575353682624078058566972,2179035628555854973919549994301,2971192717808579287289579320638,1644441127735943058672994666559974536590655,6277853103252177744349258206166376436148499782186740659520,766338026768160952059943302451532933114673439743849794,6277859095408890801051222841274190572908880371510166861124,6277847121325976148963613998484356128402100330454842258757,51427878382711878319621305016115436489768821732685070029731144,766318296406854004076425060140148390203314638630597961,51427878382697993831048318422853769252979343520800004566332748,51427535067787014114923439016934781632345454511978878996493646,51427853823858320473742497219401423243458450392962666672862543,421299389520678840100272970630200294302111523903542678228791375184,421299389520726741181945704777261333362274222568218546500906431825,421299389520726730585925029657023992646709971065530763826359612754,1897351107019765286701962727531600780632973645713184421586559660596001967946249556,11419359170840974256684272352733157388610614613,51426750325299057082954375049187850040622825048227290085766487,6277679483068732554071578985496563725661893851088644060504,6277679483068732554071578985496563725662578398233078183257,31585842473707162341482551047653049411155103515305901789702471128089048411,51426750325299057082954375049187850040620463540687093230974301,6277679483068732554071578985496563725661569574323287274846,51426750325299057082954375049187850040619577880789978576434530,31364986590609864300284638860060184596676668008385782604370288610183099747,231605493601892367430767030982546772234134699134686923351920523736761756366180,3828733714674055700718339704597190502524007331290871376140992284374373,231605493601892367430767030982546772234136028362682709477014413089026606019942,1897312203586702273992843517809023158498886969859004244669866422656266255462970727,5567650274705271967474362177709956680973603132033791218717339438134632,516739857749183996293743277698057246414619684043480316842683053417,28272154980699751883638553586736666532486253712031370203661048001845966186,1897312203586702273992843517809023158275863170359621871077836609588422749801035116,231605493601892367430767030982546772277694167198807380104688845877932303365485,3451190793542450181108221873380940738828997299871421460436290806658414,31364986590609864300284638860060184596676667691456206995326337090186687856,141256799509126676438301326066336298441184314568246453830711822185690779814690162041468280,3451284598953474695710533138105590602201683283838262752777811159594361,2535604677586573466521560888701,2905250686007333319860450296956144606003613557899587698113048081705330714692040062,421298585536729229408136782173220079158694168263276675729139348863,51428148110892652287248457021373987319604503291651558424360321,31364986590609864300284638860060184596676667691456206995326337091528471940,28272869511444530209144181062539071312989271533413486346056925866615551365,3451289536271081605010869665886850868207497773802677369469777688311179,46383186641226131101742667616374991981211011506594147926505047108558435725,135287463085033748931292520870033160025035572449520837196986698472695425257934624668267920,231605493601892367430767030982546772234124065310720644024937293271483420390801,3451226995647145619989988394592151071339247247568637645055443768096150,421299389152793107690999845768077510890307345452842310852116657559,1897366487754599694564528674573734729356062716323145228164990968177096107374851492,421299388981207485006594301907120848133291258845879698371835245990,1043086765628056867601180022595448407440487558780849910728291360110983182145777375245742159294,6277775265867002938113172948459167564520147017568420279745,421299991607440132158387805611690878572895516858747980335985636822,421299992196056118516341179901600288400766036692877213004829996506,127330109584890145294683141301473652078439005848813847251409743180299738960579148565493243,127329927289212925372085157691367567540984543389453971010477036076083182725121286905279999]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 11016712290509003582517054987369628024697833158514895188101622354376447230775567289857557338377944860774540540911180672675867541093920400770937241115089410549027372656536903771783496340605344006556192985016066836934003500916335845884021503333668109338915440850408651984462638705170190640440890552257369648051416852609387031627877986555569031357510434944063322152256342513327340554572769494631202400782730517055770226190774851258640387192782000025871037745936864855518044823403172010477448727563983896179995843702751587967818155802429800228267285188421096445000931392826572998599778854820189554291376951656034080451095088693281810708034255326113302762824419210785507397752290950645063360565109895533580900537865376057687510250946913161373417804113973736880479683373972535756682856349866074829110366841502532817808645653682044367824724641484728473546404115783345645040694938410829229664201198438449557682454961960331068797163095564867947222860366244011434658150970241377229638160114267712681149960337115257059107573393748882796725237307492171750961343948034218044537263643344476815653622680274728532950184081131010077286408038503522081562884663448708615806388466669877587546236021513570905339032690754683366530880872949703018894351880660751330373627285449029176082409112272286905815121102465455545090265144484813973236048982715597373006013645188369036870699470164717627568511414337516844945957111235901570155069165771339109423894667827883376054670135703256393592092114229908254535800628781888875062998316696866497680724184213587543701525491633679393399903679082276509967189106802392700498078758274715626260709448144630339580166813578784806149154803895835977702549446302868828437475694652308367479916389204995281220173193300022724253624599778648907967578533216746970303200055130912494333762590099710508025536494401264799101673745720848752304811391667087515250855692508885477213269236645605999800089122023822531701159323722678122526868969496977095714014306333793784183167874542396686704161673974850567420044945114596124471869348717265715689737569227944783418006171746157354407756202573174309081903519909425407414587119680449351537706224667820505948577752086136484033195610952581993397305691484265935160597544834107769896970556240866593993702491524652243370373794891592705669383799022072559428618575284677577579678107248472337053616623166269922886664849602326872737619782304036054365169653385763964573047384761482086030290407511539979770777096162029139306326281399443615431375819562587174939419434594401935161110461947626774923380038305896640979944813023782287058209890990463169316786285776550316040600593457145300982457528463564193477410856462198371042283126390646999740896205467024599600734640526801229590712245500918489848395456383099269500068123120638926253669472902392653395419857168408892012355025140611653716017341892812254513364979935777606420914607470202239127069259773636699181724960565687977986821552617130403627367375902169398316103671721695261019619710615804035122608423240843083710850990077039260593338631675494207132630627413159194490215581354690026678330014547138982147246781848217272463985080529538993277554078025330801296404704917295012845871652997755882646952301452712922452650453135226698089692416434303079748339420340624625942703760987549639545063166)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [766329988509155632093893182184952993558065332114863866,231611567623968102672290455522186962932161943950442707221346456211310750119676,6277859074216894041410114420562182205761150374673071912742,5662010088040299206755696730514525388331422303051043430025497408354272,6277859074216894041410114420562182205761150359279909124068,271419074136550442888294780752972344215698203228152975352835161716255204358127,1897366481680698938588887839743436759758617182955110844859621591181469206566582271]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 39861054658913286564238153024333052447104959528782019357580818152341388598956597164788655653557157035596322553445965687645491927743279336019526251741313452488268541105206130143622090833517823826489494841811942951607615443745009854432590501020659131878212142248322515878832361608452722638147069170512193682740601690505946052112971467980927235461005847992516547423240540679706575730367467565562013098479915918477570620951350148461687781225232994501479926490261844547044950455038199674899357350539417973551206903581113399043043427686677085566404079275392097682160598453064466225455560730452114506426294375172292051825192099034790146580176322726060340614881383801563568972886967658849593349594876848970790226122824192876122753241051154693253253011894144324002779486016835059217934533880789169801791788436580623590655974435589506787984265362671325340114003866580543490642394240413149769239613645268966223784193993727933841934719827642861142603222104834473738517655840472289674154471336799693483952794772292646165666510275098637993773846428002293886876068520668200414048752334586653859985307854031542828031036725869400663087582520888677613833433728122152704127328572130881620095646052117281984795899333205497378143742620864646684840494656937003983518125012635083722786116365963888466006317926528164428187800170107200673214242850916274049180880665773216067227383047932417258750513384515543953149867339532501225926352433380753742521348198789032942308575685392943004966552463185030450576684194994266315759453963184613901544567868746152934782166688810825827971040344710841274356650717659568170168793156062267682677688374869914818258527656433217444923904368640742992031341616130401284315725966065662034448330413488745163983420366563493856749024639457994404457790048059681964712387014359029568327897820098719572517830276460802790254197734031782815664648076493337149330993003427416473928533608767662184383382844081052171127395124023331319330950027173052882935909017565640486528389523365603921379075808963231558266683510403213893048491971984122736657109514644106771918130377518085967571390545677743881708144544991183550309282751339600436364930637928318579416093063927102427964993663261262540388035618655513905482258032861521537036704669078695943346912405644707870987671333145930219214761915936979624807391447601310329326972578250241815593811087506149562991990949194035223314216169185399532816132770024109202521389212354769876389485177481600754745154014736392648590884128489621936596766660991715845786747002661813967662034891132500073894692155832696124256276698351876559388847779076750365669081744244937110855889058763752222703293071538840220033150076464494786582430787470423214825615092939241665473414525832071795099932520405757215179102390583653064925743071828973392239365538888288)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [93544713900517412335747167251952942098104500271487]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 384 s20 14336 (Replay.Compact.unpack 384 14336 42546894369438251305896934775231488059390325956898861126536772318899401972962327125607449699558583818857939604250988237238612357663568976719020250980932905476318178583413145776246444503209245956694728038825398000430294667010145692894474447754095281690704532897233405018838268260061460267862336852675962847325271264551776793440223959755904790929707765514301081830099315672913880024630759468064707378514373297039531859223339727705991526330305259124560235241621316740929987773924896098005911833512648270352931441927419055857130190480173304233420887510997679313739857686468643784926134065563626478189119381771271058112919936711431940635362705595844773919579209903678878042981478081562302475274296513345261054342275843845999143316761991826865033992135829108080425668210104871588858847022122083797869074586711126724829648065065242921352259471808826488218718207048063038901470790653142069997218408005596896207613976310165585068271963773366390939107035656842674699470783393806193294390227267812127535679134936389278583983780676929147953668848757835042257865761946622859908836293969314411618832868122619363013651906375844472816503938166468549805431200408991766938335286958956066845435035908152148433125731103193748430305497508590827109516823141484101471037938434544700098950053059854846217601304156674111208889519522229550044138207662499103744265465675486127970070459388696362407078937361829170943677052522917484922795274825477918259687694869698368053018435423982114168564255295692906279592948080452222699926958704255101107858117347461441575403174798766230443904844673625560831258189915983532212238210171931257761921595293314672956884634153826314688942593700170172137737154713571924040383850037095256873592079817248618083938385054789256666015864537089705647670824127711354168834028771941795864593188058459214751998946811216893268304317065660115122146402519085878712480150862053751126489484316000472085213583653122328581680219803943079307758795154623104409762145750587049788690862849092564463889415859953924347267097575710591037250413069242817963112484813651797426360363333090072)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195436627847391101043935633778453748756100790023677579293097984 := by
  have h := step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))) 14719
  rw [show get s21 14719 = 115792089237316195436627847391101043935633778453748756100790023677579293097984 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have bit1 : assign z 128 = false := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h1.mp (eq.mp u))
  have bit2 : assign z 93 = false := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 94 = false := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 96 = true := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 84 = false := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 56 = true := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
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
  have bit10 : assign z 62 = false := by
    have eq : assign z 62 = true ↔ Seen z 61 0 := cell (x:=61) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 63 = false := by
    have eq : assign z 63 = true ↔ Seen z 62 0 := cell (x:=62) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089237316195436627847391101043935633778453748756100790023677579293097984 : Nat).testBit i → i=29 ∨ i=41 ∨ i=113 ∨ i=124 ∨ i=126 ∨ i=156 ∨ i=168 ∨ i=183 ∨ i=186 ∨ i=188 ∨ i=193 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195436627847391101043935633778453748756100790023677579293097984 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195436627847391101043935633778453748756100790023677579293097984 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195436627847391101043935633778453748756100790023677579293097984 : Nat).testBit i.val → i.val=29 ∨ i.val=41 ∨ i.val=113 ∨ i.val=124 ∨ i.val=126 ∨ i.val=156 ∨ i.val=168 ∨ i.val=183 ∨ i.val=186 ∨ i.val=188 ∨ i.val=193 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
